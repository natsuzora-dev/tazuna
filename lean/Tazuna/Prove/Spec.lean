import Tazuna.Prove.Rests
import Tazuna.Prove.Sound
import Tazuna.Questions.Whole
import Tazuna.Questions.Word

/-! **What the verdicts about a spec say of the spec.** -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Meaning Tazuna.Questions

variable {spec : Spec}

theorem Proved.is_true {q : Questions.Question} (hn : q.us.Named) (h : Proved q) : q.True :=
  q.true_iff.2 (h.none_breaks hn)

/-- A question that ended as `open` is not true: the state shown is one with all that is given, and there the
rule does not hold after the move. -/
theorem open_not_true {q : Questions.Question} {e : Env Run q.us.tys} (h : Breaks q.us q.breaks e) :
    ¬ q.True := fun ht => by have := q.true_iff.1 ht e h.1; rw [h.2] at this; cases this

/-! ## The cells are what the rounds say -/

/-- The cells are of these questions, and what they say was proved was. -/
structure Holds (qs : List Questions.Question) (cells : List Cell) : Prop where
  questions : cells.map (·.q) = qs
  proved : ∀ c, c ∈ cells → ∀ left, c.state = .proved left → Proved (c.asked left)

private theorem answer_q (c : Cell) (left : List RuleOf) (a : Answered) : (c.answer left a).q = c.q := by
  unfold Cell.answer; split <;> rfl

private theorem answer_ok {c : Cell} {left : List RuleOf} {a : Answered} (ha : a.Given) (hq : a.q = c.asked left)
    (hc : ∀ l, c.state = .proved l → Proved (c.asked l)) :
    ∀ l, (c.answer left a).state = .proved l → Proved ((c.answer left a).asked l) := by
  unfold Cell.answer
  split
  · rename_i how
    intro l hl
    obtain rfl : left = l := State.proved.inj hl
    have h : Proved (c.asked left) := hq ▸ ha (by rw [how])
    unfold Cell.asked at h ⊢; split at h <;> rename_i hl <;> simp only [hl] at h ⊢ <;> exact h
  · exact hc

/-- After the first answers. -/
private theorem first_ok : ∀ {as : List Answered}, (∀ a, a ∈ as → a.Given) →
    Holds (as.map (·.q)) (as.map Cell.first) := fun {as} ha =>
  ⟨by rw [List.map_map]; rfl, fun c hc left h => by
    obtain ⟨a, hm, rfl⟩ := List.mem_map.1 hc
    unfold Cell.first at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i how
      obtain rfl := State.proved.inj h
      exact ha a hm (by rw [how])
    · cases h⟩

private theorem Holds.cons {qs : List Questions.Question} {cells : List Cell} {c : Cell} (h : Holds qs cells)
    (hc : ∀ left, c.state = .proved left → Proved (c.asked left)) : Holds (c.q :: qs) (c :: cells) :=
  ⟨congrArg (c.q :: ·) h.questions, fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hc
    · exact h.proved d hd⟩

private theorem merge_ok (tries : List (Cell × Option (List RuleOf))) : ∀ {as : List Answered},
    as.map (·.q) = tries.filterMap (fun x => x.2.map x.1.asked) → (∀ a, a ∈ as → a.Given) →
    (∀ x, x ∈ tries → ∀ left, x.1.state = .proved left → Proved (x.1.asked left)) →
    Holds (tries.map (·.1.q)) (merge tries as) := by
  induction tries with
  | nil =>
    intro as _ _ _
    rw [merge]
    exact ⟨rfl, fun _ hc => absurd hc List.not_mem_nil⟩
  | cons x cs ih =>
    obtain ⟨c, left⟩ := x
    intro as h ha hc
    have hc0 := hc _ (List.mem_cons_self ..)
    have hcs := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    cases left with
    | none => rw [merge] <;> first | exact (ih h ha hcs).cons hc0 | exact fun _ _ _ h => nomatch h
    | some left =>
      cases as with
      | nil => exact nomatch (show [] = c.asked left :: cs.filterMap _ from h)
      | cons a as =>
        have h : a.q :: as.map (·.q) = c.asked left :: cs.filterMap (fun x => x.2.map x.1.asked) := h
        obtain ⟨h1, h2⟩ := List.cons.inj h
        have := (ih h2 (fun b hb => ha b (List.mem_cons_of_mem _ hb)) hcs).cons
          (answer_ok (ha a (List.mem_cons_self ..)) h1 hc0)
        rw [answer_q] at this
        rw [merge] <;> first | exact this | rfl

theorem round_ok {pick : Cell → Option (List RuleOf)} {qs : List Questions.Question} {cells cells' : List Cell}
    (hc : Holds qs cells) (h : (round pick cells).Gives cells') : Holds qs cells' := by
  unfold round at h
  dsimp only at h
  split at h
  · obtain rfl : cells = cells' := h; exact hc
  · obtain ⟨as, h1, h2, h3⟩ := h
    obtain rfl : merge _ as = cells' := h3
    have := merge_ok _ h1 h2 fun x hx => by
      obtain ⟨c, hm, rfl⟩ := List.mem_map.1 hx; exact hc.proved c hm
    rw [List.map_map] at this
    exact ⟨this.questions.trans hc.questions, this.proved⟩

theorem spread_ok {order : List RuleOf} {qs : List Questions.Question} : ∀ {n : Nat} {bad : List RuleOf}
    {cells : List Cell} {b : List RuleOf} {cells' : List Cell}, Holds qs cells →
    (spread order n bad cells).Gives (b, cells') → Holds qs cells'
  | 0, _, _, _, _, hc, h => by cases (show (_, _) = (_, _) from h); exact hc
  | n + 1, _, _, _, _, hc, h => by
      obtain ⟨cells, h1, h⟩ := Plan.gives_bind h
      have hc := round_ok hc h1
      dsimp only at h
      split at h
      · cases (show (_, _) = (_, _) from h); exact hc
      · exact spread_ok hc h

theorem leaveOut_ok {open_ bad : List RuleOf} {qs : List Questions.Question} : ∀ {bs : List RuleOf}
    {cells cells' : List Cell}, Holds qs cells → (leaveOut open_ bad bs cells).Gives cells' → Holds qs cells'
  | [], _, _, hc, h => by obtain rfl := (show _ = _ from h); exact hc
  | _ :: _, _, _, hc, h => by
      obtain ⟨cells, h1, h⟩ := Plan.gives_bind h
      exact leaveOut_ok (round_ok hc h1) h

theorem whole_ok {js : List (RuleOf × Judged)} (h : (whole spec).Gives js) :
    ∃ bad cells, js = judge spec bad cells ∧ Holds (allOf spec) cells := by
  obtain ⟨cells, ⟨as, hq, ha, h1⟩, h⟩ := Plan.gives_bind h
  obtain rfl : as.map Cell.first = cells := h1
  have hc := hq ▸ first_ok ha
  dsimp only at h
  split at h
  · exact ⟨_, _, (show _ = _ from h).symm, hc⟩
  · obtain ⟨⟨bad, cells⟩, h1, h⟩ := Plan.gives_bind h
    have hc := spread_ok hc h1
    obtain ⟨cells, h1, h⟩ := Plan.gives_bind h
    exact ⟨_, _, (show _ = _ from h).symm, leaveOut_ok hc h1⟩

/-! ## What a verdict says -/

private theorem reach_mem {takes : RuleOf → List RuleOf} {open_ bad : List RuleOf} {r : RuleOf} (set : List RuleOf)
    (h : r ∈ set) : r ∈ reach takes open_ bad set := by
  fun_induction reach takes open_ bad set with
  | case1 => exact h
  | case2 set b _ ih => exact ih (List.mem_cons_of_mem _ h)

private theorem reach_closed {takes : RuleOf → List RuleOf} {open_ bad : List RuleOf} (set : List RuleOf) :
    ∀ x, x ∈ reach takes open_ bad set → x ∉ open_ → ∀ b, b ∈ takes x → b ∈ bad → b ∈ reach takes open_ bad set := by
  fun_induction reach takes open_ bad set with
  | case2 set b _ ih => exact ih
  | case1 set h =>
    intro x hx ho b hb hm
    have := List.find?_eq_none.1 h b hm
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.contains_iff_mem, not_and,
      not_exists] at this
    refine Classical.byContradiction fun hn => ?_
    exact this (by simpa using hn) x hx (by simpa using ho) hb

/-- What such a cell says: its question is true of these rules, where all are that its proof is given. -/
private theorem cell_true {c : Cell} (hn : c.q.us.Named) {left : List RuleOf} (hs : c.state = .proved left)
    (hp : Proved (c.asked left)) {these : RuleOf → Prop} (sub : ∀ r, r ∈ c.takes → these r) : c.q.TrueOf these := by
  have sub : ∀ p, p ∈ (c.asked left).premises → ∀ r, p.rule = some r → these r := fun p hm r hr => sub r (by
    unfold Cell.takes; rw [hs]; exact (c.asked left).setup.written.rules.get.2 p hm r hr)
  have is : ∃ l, c.asked left = { c.q with lead := l } ∨ c.asked left = { c.q.without left.contains with lead := l } := by
    unfold Cell.asked; split
    · exact ⟨_, .inl rfl⟩
    · exact ⟨_, .inr rfl⟩
  revert hp sub
  generalize c.asked left = q at is
  obtain ⟨l, rfl | rfl⟩ := is
  · exact fun hp sub e he hg => hp.is_true hn e he fun p hm => hg p hm fun r hr =>
      sub p hm r hr
  · exact fun hp sub e he hg => (Proved.is_true (q := c.q.without left.contains) hn hp) e he fun p hm =>
      hg p (List.mem_filter.1 hm).1 fun r hr =>
      sub p hm r hr

private theorem all_named {q : Questions.Question} (h : q ∈ allOf spec) : q.us.Named := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, _, h⟩ := List.mem_flatMap.1 h; exact questions_named q h
  · obtain ⟨x, _, h⟩ := List.mem_flatMap.1 h; exact words_named q h

/-- The rules that a verdict of `holds` speaks of, and what is known of them: each is assumed, or was proved
with nothing but the others of them given. -/
private theorem judged {bad : List RuleOf} {cells : List Cell} (hc : Holds (allOf spec) cells)
    {r : RuleOf} {restsOn : List RuleOf} (h : (r, .holds restsOn) ∈ judge spec bad cells) :
    ∃ these : RuleOf → Prop, these r ∧ ∀ x, these x → x ∈ restsOn ∨
      x ∉ atStart spec ∧ ∀ q, q ∈ allOf spec → q.rule = x → q.TrueOf these := by
  unfold judge at h
  dsimp only at h
  generalize hb : (if apartFrom bad (openRules spec cells) cells = true then bad else ruleOrder spec cells) = b at h
  have ordered : ∀ c, c ∈ cells → c.q.rule ∈ ruleOrder spec cells := fun c hm =>
    List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_map.2 ⟨c, hm, rfl⟩))
  have started : ∀ x, x ∈ atStart spec → x ∈ openRules spec cells := fun x hx =>
    List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_append_right _ hx)), by simp [hx]⟩
  have missing : ∀ c, c ∈ cells → ∀ how, c.state = .noProof how → c.q.rule ∈ openRules spec cells := fun c hm how hn =>
    List.mem_filter.2 ⟨ordered c hm, by
      simp only [Bool.or_eq_true, List.contains_iff_mem]
      exact .inr (List.mem_map.2 ⟨⟨c.q, how⟩, List.mem_filterMap.2 ⟨c, hm, by unfold Cell.unproved; rw [hn]⟩, rfl⟩)⟩
  have apart : (∀ x, x ∈ openRules spec cells → x ∈ b) ∧
      ∀ c, c ∈ cells → c.q.rule ∈ b ∨ ∀ x, x ∈ c.takes → x ∉ b := by
    subst hb
    split
    · rename_i h
      simp only [apartFrom, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true,
        List.isEmpty_iff, Bool.not_eq_true'] at h
      refine ⟨h.1, fun c hm => h.2.elim (fun e => .inr fun x _ => by simp [e]) fun h => (h c hm).imp id fun h x hx => ?_⟩
      simpa using h x hx
    · exact ⟨fun x hx => (List.mem_filter.1 hx).1, fun c hm => .inl (ordered c hm)⟩
  /- of a rule that is not open, where its proofs are given only these -/
  have closed : ∀ {these : RuleOf → Prop} {x : RuleOf}, x ∉ openRules spec cells →
      (∀ c, c ∈ cells → c.q.rule = x → ∀ y, y ∈ c.takes → these y) →
      x ∉ atStart spec ∧ ∀ q, q ∈ allOf spec → q.rule = x → q.TrueOf these := fun {these x} hx sub => by
    refine ⟨fun h => hx (started x h), fun q hq hr => ?_⟩
    have hq' := hq
    rw [← hc.questions] at hq'
    obtain ⟨c, hm, rfl⟩ := List.mem_map.1 hq'
    cases hs : c.state with
    | noProof how => exact absurd (hr ▸ missing c hm how hs) hx
    | proved left => exact cell_true (all_named hq) hs (hc.proved c hm left hs) (sub c hm hr)
  obtain ⟨x, hx, he⟩ := List.mem_map.1 h
  clear h
  have h := (Prod.mk.inj he).2
  obtain rfl := (Prod.mk.inj he).1
  clear he
  split at h
  · cases h
  rename_i hs
  split at h
  · cases h
  rename_i none
  have ho : x ∉ openRules spec cells := fun h => by
    have h := (List.mem_filter.1 h).2
    simp only [Bool.or_eq_true, hs, Bool.false_eq_true, false_or, List.contains_iff_mem] at h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    exact List.filter_eq_nil_iff.1 none u hu (beq_self_eq_true _)
  split at h
  · rename_i hbad
    let set := reach (takesOf cells) (openRules spec cells) b [x]
    obtain rfl := Judged.holds.inj h
    refine ⟨fun y => y ∉ b ∨ y ∈ set, .inr (reach_mem _ (List.mem_singleton.2 rfl)), fun y hy => ?_⟩
    by_cases hyo : y ∈ openRules spec cells
    · refine .inl (List.mem_filter.2 ⟨hyo, ?_⟩)
      simpa using hy.resolve_left fun hn => hn (apart.1 y hyo)
    · refine .inr (closed hyo fun c hm hr z hz => ?_)
      rcases hy with hy | hy
      · exact .inl ((apart.2 c hm).resolve_left (hr ▸ hy) z hz)
      · by_cases hzb : z ∈ b
        · exact .inr (reach_closed _ y hy hyo z (List.mem_flatMap.2 ⟨c, List.mem_filter.2 ⟨hm, by simp [hr]⟩, hz⟩) hzb)
        · exact .inl hzb
  · rename_i hbad
    have hbad : x ∉ b := by simpa using hbad
    refine ⟨fun y => y ∉ b, hbad, fun y hy => ?_⟩
    exact .inr (closed (fun h => hy (apart.1 y h)) fun c hm hr => (apart.2 c hm).resolve_left (hr ▸ hy))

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
  obtain ⟨bad, cells, rfl, hc⟩ := whole_ok h
  obtain ⟨these, hr, hall⟩ := judged hc hr
  exact (hold_together (judged_shown hall) run).mono fun _ e => e ▸ hr

/-- The step itself: where it is broken in a step of such a run, a promise that it rests on, or one of a
company outside, is broken in the same step. That a deadline is missed in it excuses nobody. -/
theorem holds_in_step_if (h : (whole spec).Gives js) (hr : (r, .holds restsOn) ∈ js) (service : ¬ r.Outside)
    (not : r ∉ restsOn) {w : World spec} (run : Without (Assumed restsOn) w) {e : Event spec} (can : w.can e)
    (promises : ∀ p, Assumed restsOn p → p.IsPromise → ¬ brokenIn w e p) :
    ¬ brokenIn w e r := by
  obtain ⟨bad, cells, rfl, hc⟩ := whole_ok h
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
  obtain ⟨bad, cells, rfl, hc⟩ := whole_ok h
  obtain ⟨these, hr, hall⟩ := judged hc hr
  exact word_shown hd ((hall _ hr).resolve_left not).2 (all_shared (hold_together (judged_shown hall) run) everyone_is)

/-! ## Where every rule holds -/

/-- Then nothing rests on anything. -/
private theorem all_judged (h : (whole spec).Gives js) (all : ∀ x, x ∈ js → x.2 = .holds []) (x : RuleOf) :
    x ∉ atStart spec ∧ ∀ q, q ∈ allOf spec → q.rule = x → q.TrueOf fun _ => True := by
  obtain ⟨bad, cells, rfl, hc⟩ := whole_ok h
  have one : ∀ {x}, x ∈ ruleOrder spec cells → x ∉ atStart spec ∧
      ∀ q, q ∈ allOf spec → q.rule = x → q.TrueOf fun _ => True := fun {x} hx => by
    have hm : (x, _) ∈ judge spec bad cells := List.mem_map.2 ⟨x, hx, rfl⟩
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

/-! ## A party alone

`explore` runs one service among others that say anything that keeps their word, though the spec may have them say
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
  obtain ⟨bad, cells, rfl, hc⟩ := whole_ok h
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
  obtain ⟨bad, cells, rfl, hc⟩ := whole_ok h
  obtain ⟨these, hr, hall⟩ := judged hc hr
  rw [← everyone_parties] at run
  exact word_shown hd ((hall _ hr).resolve_left List.not_mem_nil).2 (shared_known run)

end

end Tazuna.Prove
