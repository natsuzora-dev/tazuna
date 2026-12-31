import Next.Questions.Fact
import Next.Meaning.Kept

/-! **What is known of every state of a run in which nothing was broken yet**, in the words of the
meaning, and that each step keeps it. A fact of a question says one of these; see `Questions.Facts`. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics}

/-- What all can see. -/
structure SharedKnown (kept : RuleOf → Prop) (peers : List (Peer ts)) (sh : Shared ts) : Prop where
  fits : ∀ e, e ∈ sh.sent → e.message.Fits sh.step (ts.message e.topic) ∧ e.time ≤ sh.now ∧ e.step < sh.step
  apart : sh.sent.Pairwise fun a b => a.key ≠ b.key
  /-- of two messages, the one of no later step was sent no later -/
  order : ∀ a, a ∈ sh.sent → ∀ b, b ∈ sh.sent → a.step ≤ b.step → a.time ≤ b.time
  /-- each of these promises was kept, judged by the past of the message -/
  promises : ∀ p, p ∈ peers → ∀ x, x ∈ p.party.sends → onlyOne peers x.topic = true →
    ∀ r, r ∈ x.promises → kept ⟨p.who, .promise (ts.get x.topic).name r.name⟩ → ∀ e, e ∈ sh.sent → e.topic = x.topic →
      holds r.holds (e.message, .n e.time, asPast (e.before sh.sent), ()) = true
  /-- and each of these deadlines met where the clock has left it, by what had been sent then -/
  deadlines : ∀ p, p ∈ peers → ∀ d, d ∈ p.party.deadlines → kept ⟨p.who, .deadline d.name⟩ → ∀ e, e ∈ sh.sent →
    e.topic = d.after → ∀ t, dueTime d.due e.toTimed = some t → t < sh.now →
      holds d.done (e.message, asPast (sh.sent.filter (·.time ≤ t)), ()) = true

/-- And what a service has for itself. -/
structure Known (kept : RuleOf → Prop) (s : Service ts) (around : Around ts) (v : View ts) : Prop where
  shared : SharedKnown kept (withSelf s around) v.toShared
  data : v.data.Fits v.step s.data
  events : ∀ e, e ∈ v.events → e.message.Fits v.step s.event ∧ e.time ≤ v.now
  /-- only what was sent is heard, so nothing of this step or a later one -/
  heard : ∀ k, v.heard.contains k = true → k.2.1 < v.step
  arrived : ∀ h, h ∈ s.hears → ∀ n, h.lateBy = .atMost n → ∀ e, e ∈ v.sent → e.topic = h.topic →
    v.heard.contains e.key = true ∨ v.now ≤ e.time + n
  /-- none of these rules of its own is broken now -/
  now : ∀ t, kept ⟨around.me, t⟩ → t ∉ brokenNow s v

theorem Known.fits {kept : RuleOf → Prop} {s : Service ts} {around : Around ts} {v : View ts}
    (h : Known kept s around v) : Fits s v :=
  ⟨h.data, h.events, h.shared.fits, h.shared.apart⟩

/-! ## What all can see is kept -/

theorem mem_leaving {sh : Shared ts} {ms : List (ts.One × Val)} {e : Entry ts}
    (h : e ∈ sh.leaving ms) : (e.topic, e.message) ∈ ms ∧ e.time = sh.now ∧ e.step = sh.step := by
  obtain ⟨⟨⟨t, m⟩, i⟩, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨List.fst_mem_of_mem_zipIdx hm, rfl, rfl⟩

theorem not_failed {takes : List Ty} {rules : List (Rule takes)} {args : Env Run takes}
    (h : fail rules args = []) : ∀ r, r ∈ rules → holds r.holds args = true := fun r hr => by
  simp only [fail, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false] at h
  exact h r hr

/-- What one party promises of the messages that it says. -/
theorem said_keeps {p : Party ts} {sh : Shared ts} {ms : List (ts.One × Val)} {x : Sends ts}
    (hx : x ∈ p.sends) {r} (hr : r ∈ x.promises)
    (h : .promise (ts.get x.topic).name r.name ∉ brokenBySaying p sh ms) {e : Entry ts} (he : e ∈ sh.leaving ms) (ht : e.topic = x.topic) :
    holds r.holds (e.message, .n e.time, asPast (e.before (sh.say ms).sent), ()) = true := by
  refine Classical.byContradiction fun hn => h ?_
  simp only [brokenBySaying, brokenPromises, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_map, fail]
  exact ⟨e, he, x, ⟨hx, ht.symm⟩, _, ⟨r, ⟨hr, by simpa using hn⟩, rfl⟩, rfl⟩

private theorem unique_peer {peers : List (Peer ts)} {t : ts.One} (h : onlyOne peers t = true) {p q : Peer ts}
    (hp : p ∈ peers) (hq : q ∈ peers) (ht : p.speaks t = true) (hu : q.speaks t = true) : p = q := by
  simp only [onlyOne, beq_iff_eq, List.length_eq_one_iff] at h
  obtain ⟨a, ha⟩ := h
  have : ∀ x, x ∈ peers → x.speaks t = true → x = a := fun x hx hs => by
    have : x ∈ peers.filter (·.speaks t) := List.mem_filter.2 ⟨hx, hs⟩
    rw [ha] at this; simpa using this
  rw [this p hp ht, this q hq hu]

theorem speaks_of {p : Peer ts} {x : Sends ts} (h : x ∈ p.party.sends) : p.speaks x.topic = true :=
  List.any_eq_true.2 ⟨x, h, by simp⟩

theorem canSay_speaks {p : Party ts} {sh : Shared ts} {ms : List (ts.One × Val)} (h : canSay p sh ms = true)
    {e : Entry ts} (he : e ∈ sh.leaving ms) : p.sends.any (·.topic == e.topic) = true := by
  have := List.all_eq_true.1 h _ (mem_leaving he).1
  simp only [Bool.and_eq_true] at this
  exact this.1.1

variable {kept : RuleOf → Prop} {peers : List (Peer ts)} {sh : Shared ts}

theorem before_say (h : SharedKnown kept peers sh) (ms : List (ts.One × Val)) {e : Entry ts} (he : e ∈ sh.sent) :
    e.before (sh.say ms).sent = e.before sh.sent := by
  unfold Entry.before
  change (sh.leaving ms ++ sh.sent).filter _ = _
  rw [List.filter_append, List.filter_eq_nil_iff.2, List.nil_append]
  intro o ho
  have := (mem_leaving ho).2.2
  have := (h.fits e he).2.2
  simp; omega

/-- **Whoever says something, and breaks none of these promises.** -/
theorem SharedKnown.say (h : SharedKnown kept peers sh) {q : Peer ts} (hq : q ∈ peers) {ms : List (ts.One × Val)}
    (can : canSay q.party sh ms = true) (keeps : ∀ t, kept ⟨q.who, t⟩ → t ∉ brokenBySaying q.party sh ms) :
    SharedKnown kept peers (sh.say ms) where
  fits e he := by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨hm, ht, hn⟩ := mem_leaving he
      have := List.all_eq_true.1 can _ hm
      simp only [Bool.and_eq_true] at this
      change _ ∧ e.time ≤ sh.now ∧ e.step < sh.step + 1
      exact ⟨⟨belongs_iff.1 this.1.2, this.2⟩, by omega, by omega⟩
    · obtain ⟨hf, ht, hn⟩ := h.fits e he
      change e.message.Fits (sh.step + 1) _ ∧ e.time ≤ sh.now ∧ e.step < sh.step + 1
      exact ⟨hf.mono (by omega), ht, by omega⟩
  apart := by
    refine List.pairwise_append.2 ⟨?_, h.apart, fun a ha b hb he => ?_⟩
    · unfold Shared.leaving
      rw [List.pairwise_map]
      have : (ms.zipIdx.map Prod.snd).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range'
      rw [List.Nodup, List.pairwise_map] at this
      exact this.imp fun h he => h (by simpa [Entry.key] using congrArg (·.2.2) he)
    · have h₁ := (mem_leaving ha).2.2
      have h₂ := (h.fits b hb).2.2
      have : a.step = b.step := congrArg (·.2.1) he
      omega
  order a ha b hb hs := by
    rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
    · rw [(mem_leaving ha).2.1, (mem_leaving hb).2.1]; exact Int.le_refl _
    · have := (mem_leaving ha).2.2; have := (h.fits b hb).2.2; omega
    · rw [(mem_leaving hb).2.1]; exact (h.fits a ha).2.1
    · exact h.order a ha b hb hs
  promises p hp x hx ho r hr hk e he ht := by
    rcases List.mem_append.1 he with he | he
    · have hs : q.speaks x.topic = true := ht ▸ canSay_speaks can he
      cases unique_peer ho hp hq (speaks_of hx) hs
      exact said_keeps hx hr (keeps _ hk) he ht
    · rw [before_say h ms he]; exact h.promises p hp x hx ho r hr hk e he ht
  deadlines p hp d hd hk e he ht t hdue hlt := by
    change t < sh.now at hlt
    have hf : (sh.say ms).sent.filter (·.time ≤ t) = sh.sent.filter (·.time ≤ t) := by
      change (sh.leaving ms ++ sh.sent).filter _ = _
      rw [List.filter_append, List.filter_eq_nil_iff.2, List.nil_append]
      intro o ho
      have := (mem_leaving ho).2.1
      simp; omega
    rw [hf]
    rcases List.mem_append.1 he with he | he
    · have h1 := (mem_leaving he).2.1
      obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.1 hdue
      have h2 : e.toTimed.time ≤ max n e.toTimed.time := Int.le_max_right ..
      omega
    · exact h.deadlines p hp d hd hk e he ht t hdue hlt

theorem met_done {d : Deadline ts} {p : Party ts} (hd : d ∈ p.deadlines) (h : .deadline d.name ∉ missed p sh 1)
    {e : Entry ts} (he : e ∈ sh.sent) (ht : e.topic = d.after) (hdue : dueTime d.due e.toTimed = some sh.now) :
    holds d.done (e.message, asPast sh.sent, ()) = true := by
  have h : unmetOf d sh 1 = [] := Classical.byContradiction fun hn =>
    h (List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, by simpa using hn⟩, rfl⟩)
  simp only [unmetOf, unmet, List.filter_eq_nil_iff] at h
  have := h e.toTimed (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [ht]⟩, rfl⟩)
  rw [hdue] at this
  have lt : sh.now < sh.now + 1 := by omega
  simpa [lt] using this

/-- **The clock goes on**, and none of these deadlines is missed in the instant that it leaves. -/
theorem SharedKnown.wait (h : SharedKnown kept peers sh)
    (met : ∀ p, p ∈ peers → ∀ t, kept ⟨p.who, t⟩ → t ∉ missed p.party sh 1) : SharedKnown kept peers (sh.wait 1) where
  fits e he := by
    obtain ⟨hf, ht, hn⟩ := h.fits e he
    exact ⟨hf, by change e.time ≤ sh.now + 1; omega, hn⟩
  apart := h.apart
  order := h.order
  promises := h.promises
  deadlines p hp d hd hk e he ht t hdue hlt := by
    change t < sh.now + 1 at hlt
    by_cases hn : t < sh.now
    · exact h.deadlines p hp d hd hk e he ht t hdue hn
    · have : t = sh.now := by omega
      subst this
      change holds d.done (e.message, asPast (sh.sent.filter (·.time ≤ sh.now)), ()) = true
      rw [List.filter_eq_self.2 fun o ho => by simpa using (h.fits o ho).2.1]
      exact met_done hd (met p hp _ hk) he ht hdue

theorem SharedKnown.start (peers : List (Peer ts)) (now : Int) :
    SharedKnown kept peers { now, step := 0, sent := [] } :=
  ⟨nofun, .nil, nofun, fun _ _ _ _ _ _ _ _ => nofun, fun _ _ _ _ _ => nofun⟩

/-! ## What a service has is kept -/

variable {s : Service ts} {around : Around ts} {v : View ts}

/-- What can happen next as far as the others are concerned: one of them acts, and breaks none
of these promises. -/
def Fair (kept : RuleOf → Prop) (others : List (Peer ts)) (v : View ts) : Move s → Prop
  | .other p ms => ∃ q, q ∈ others ∧ q.party = p ∧ ∀ t, kept ⟨q.who, t⟩ → t ∉ brokenBySaying p v.toShared ms
  | _ => True

/-- The others miss none of these deadlines as the clock leaves this instant. -/
def Meets (kept : RuleOf → Prop) (others : List (Peer ts)) (v : View ts) : Move s → Prop
  | .clock => ∀ q, q ∈ others → ∀ t, kept ⟨q.who, t⟩ → t ∉ missed q.party v.toShared 1
  | _ => True

/-- What is broken after a step was broken in it. -/
theorem brokenNow_sub {m : Move s} {t : Target} (h : t ∈ brokenNow s (after v m)) : t ∈ broken s v m := by
  cases m with
  | own a => exact List.mem_append_left _ h
  | other p ms => exact h
  | clock => exact List.mem_append_left _ h

theorem known_start (now : Int) (h : ∀ t, kept ⟨around.me, t⟩ → t ∉ brokenNow s (start s now)) :
    Known kept s around (start s now) where
  shared := .start _ now
  data := (start_fits s now).data
  events := nofun
  heard k h := by simp [Meaning.start] at h
  arrived _ _ _ _ _ := nofun
  now := h

/-- **A step in which the service breaks none of these rules leaves what is known.** -/
theorem Known.step (h : Known kept s around v) {m : Move s} (hc : can v m = true)
    (fair : Fair kept around.others v m) (meets : Meets kept around.others v m)
    (hb : ∀ t, kept ⟨around.me, t⟩ → t ∉ broken s v m) : Known kept s around (after v m) := by
  have fits := after_fits h.fits hc
  have now : ∀ t, kept ⟨around.me, t⟩ → t ∉ brokenNow s (after v m) := fun t hk ht => hb t hk (brokenNow_sub ht)
  cases m with
  | own a =>
    have keeps : ∀ t, kept ⟨around.me, t⟩ → t ∉ brokenBySaying s.party v.toShared (a.says v) := fun t hk ht =>
      hb t hk (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ht)))
    have more : ∀ k, v.heard.contains k = true → (a.own v).heard.contains k = true := fun k hk => by
      cases a with
      | hear i key => simp only [Act.own, Std.HashSet.contains_insert, hk, Bool.or_true]
      | _ => exact hk
    refine ⟨h.shared.say (q := ⟨s.party, around.me⟩) (by simp) (says_canSay h.fits hc) keeps, fits.data,
      fits.events, fun k hk => ?_, fun i hi n hn e he ht => ?_, now⟩
    · change k.2.1 < v.step + 1
      have old : v.heard.contains k = true → k.2.1 < v.step + 1 := fun hk => by have := h.heard k hk; omega
      cases a with
      | hear i key =>
        change (v.heard.insert key).contains k = true at hk
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hk
        rcases hk with rfl | hk
        · simp only [can, Act.can, Option.any_eq_true] at hc
          obtain ⟨e, he, _⟩ := hc
          have hm := List.mem_of_find?_eq_some he
          have hk : e.key = key := by simpa using List.find?_some he
          have := (h.shared.fits e hm).2.2
          rw [← hk]; change e.step < _; omega
        · exact old hk
      | command => exact old hk
      | fire => exact old hk
    · change (a.own v).heard.contains e.key = true ∨ v.now ≤ e.time + n
      rcases List.mem_append.1 he with he | he
      · right; have := (mem_leaving he).2.1; omega
      · exact (h.arrived i hi n hn e he ht).imp (more _) id
  | other p ms =>
    obtain ⟨q, hq, rfl, hk⟩ := fair
    refine ⟨h.shared.say (List.mem_cons_of_mem _ hq) hc hk, fits.data, fits.events, fun k hk => ?_,
      fun i hi n hn e he ht => ?_, now⟩
    · change k.2.1 < v.step + 1; have := h.heard k hk; omega
    · change v.heard.contains e.key = true ∨ v.now ≤ e.time + n
      rcases List.mem_append.1 he with he | he
      · right; have := (mem_leaving he).2.1; omega
      · exact h.arrived i hi n hn e he ht
  | clock =>
    refine ⟨h.shared.wait fun p hp t hk ht => ?_, fits.data, fits.events, h.heard, fun i hi n hn e he ht => ?_,
      now⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hb t hk (List.mem_append_right _ (List.mem_append_left _ ht))
      · exact meets p hp t hk ht
    · change v.heard.contains e.key = true ∨ v.now + 1 ≤ e.time + n
      refine Classical.byContradiction fun hx => ?_
      rw [not_or] at hx
      have hm : e.time + n ∈ s.hears.flatMap (lastArrivals · v) := List.mem_flatMap.2 ⟨i, hi, by
        simp only [lastArrivals, hn, List.mem_map, List.mem_filter]
        exact ⟨e, ⟨he, by simpa [ht] using hx.1⟩, rfl⟩⟩
      have := List.all_eq_true.1 hc _ (List.mem_append_left _ hm)
      simp only [decide_eq_true_eq] at this
      exact hx.2 this

end Tazuna.Questions
