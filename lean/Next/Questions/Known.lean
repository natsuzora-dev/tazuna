import Next.Questions.Fact
import Next.Meaning.Kept

/-! **What is known of every state of a run in which nothing was broken yet**, in the words of the
meaning, and that each step keeps it. A fact of a question says one of these; see `Questions.Facts`. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics}

/-- What all can see. -/
structure SharedKnown (peers : List (Peer ts)) (sh : Shared ts) : Prop where
  fits : ∀ e, e ∈ sh.sent → e.message.Fits sh.step (ts.message e.topic) ∧ e.time ≤ sh.now ∧ e.step < sh.step
  apart : sh.sent.Pairwise fun a b => a.key ≠ b.key
  /-- of two messages, the one of no later step was sent no later -/
  order : ∀ a, a ∈ sh.sent → ∀ b, b ∈ sh.sent → a.step ≤ b.step → a.time ≤ b.time
  /-- who keeps its word kept its promises, judged by the past of the message -/
  promises : ∀ p, p ∈ peers → p.keeps = true → ∀ x, x ∈ p.party.sends → onlyOne peers x.topic = true →
    ∀ r, r ∈ x.promises → ∀ e, e ∈ sh.sent → e.topic = x.topic →
      holds r.holds (e.message, .n e.time, asPast (e.before sh.sent), ()) = true
  /-- and met every deadline that the clock has left, by what had been sent then -/
  deadlines : ∀ p, p ∈ peers → p.keeps = true → ∀ d, d ∈ p.party.deadlines → ∀ e, e ∈ sh.sent →
    e.topic = d.after → ∀ t, dueTime d.due e.toTimed = some t → t < sh.now →
      holds d.done (e.message, asPast (sh.sent.filter (·.time ≤ t)), ()) = true

/-- And what a service has for itself. -/
structure Known (s : Service ts) (peers : List (Peer ts)) (v : View ts) : Prop where
  shared : SharedKnown peers v.toShared
  data : v.data.Fits v.step s.data
  events : ∀ e, e ∈ v.events → e.message.Fits v.step s.event ∧ e.time ≤ v.now
  /-- only what was sent is heard, so nothing of this step or a later one -/
  heard : ∀ k, v.heard.contains k = true → k.2.1 < v.step
  arrived : ∀ h, h ∈ s.hears → ∀ n, h.lateBy = .atMost n → ∀ e, e ∈ v.sent → e.topic = h.topic →
    v.heard.contains e.key = true ∨ v.now ≤ e.time + n
  always : fail s.always (v.data, v.ownPast, ()) = []
  rows : tooLate s v = []

theorem Known.fits {s : Service ts} {peers : List (Peer ts)} {v : View ts} (h : Known s peers v) : Fits s v :=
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
theorem said_keeps {p : Party ts} {sh : Shared ts} {ms : List (ts.One × Val)}
    (h : brokenBySaying p sh ms = []) {x : Sends ts} (hx : x ∈ p.sends) {r} (hr : r ∈ x.promises)
    {e : Entry ts} (he : e ∈ sh.leaving ms) (ht : e.topic = x.topic) :
    holds r.holds (e.message, .n e.time, asPast (e.before (sh.say ms).sent), ()) = true := by
  simp only [brokenBySaying, brokenPromises, List.flatMap_eq_nil_iff, List.mem_filter, beq_iff_eq,
    List.map_eq_nil_iff] at h
  exact not_failed (h e he x ⟨hx, ht.symm⟩) r hr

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

variable {peers : List (Peer ts)} {sh : Shared ts}

theorem before_say (h : SharedKnown peers sh) (ms : List (ts.One × Val)) {e : Entry ts} (he : e ∈ sh.sent) :
    e.before (sh.say ms).sent = e.before sh.sent := by
  unfold Entry.before
  change (sh.leaving ms ++ sh.sent).filter _ = _
  rw [List.filter_append, List.filter_eq_nil_iff.2, List.nil_append]
  intro o ho
  have := (mem_leaving ho).2.2
  have := (h.fits e he).2.2
  simp; omega

/-- **Whoever says something, and keeps its promises if it is one that keeps its word.** -/
theorem SharedKnown.say (h : SharedKnown peers sh) {q : Peer ts} (hq : q ∈ peers) {ms : List (ts.One × Val)}
    (can : canSay q.party sh ms = true) (kept : q.keeps = true → brokenBySaying q.party sh ms = []) :
    SharedKnown peers (sh.say ms) where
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
  promises p hp hk x hx ho r hr e he ht := by
    rcases List.mem_append.1 he with he | he
    · have hs : q.speaks x.topic = true := ht ▸ canSay_speaks can he
      cases unique_peer ho hp hq (speaks_of hx) hs
      exact said_keeps (kept hk) hx hr he ht
    · rw [before_say h ms he]; exact h.promises p hp hk x hx ho r hr e he ht
  deadlines p hp hk d hd e he ht t hdue hlt := by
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
    · exact h.deadlines p hp hk d hd e he ht t hdue hlt

theorem met_done {d : Deadline ts} {p : Party ts} (hd : d ∈ p.deadlines) (h : missed p sh 1 = [])
    {e : Entry ts} (he : e ∈ sh.sent) (ht : e.topic = d.after) (hdue : dueTime d.due e.toTimed = some sh.now) :
    holds d.done (e.message, asPast sh.sent, ()) = true := by
  simp only [missed, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false,
    List.isEmpty_iff] at h
  have h := h d hd
  simp only [unmetOf, unmet, List.filter_eq_nil_iff] at h
  have := h e.toTimed (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [ht]⟩, rfl⟩)
  rw [hdue] at this
  have lt : sh.now < sh.now + 1 := by omega
  simpa [lt] using this

/-- **The clock goes on**, and who keeps its word met what fell due in the instant that it leaves. -/
theorem SharedKnown.wait (h : SharedKnown peers sh)
    (met : ∀ p, p ∈ peers → p.keeps = true → missed p.party sh 1 = []) : SharedKnown peers (sh.wait 1) where
  fits e he := by
    obtain ⟨hf, ht, hn⟩ := h.fits e he
    exact ⟨hf, by change e.time ≤ sh.now + 1; omega, hn⟩
  apart := h.apart
  order := h.order
  promises := h.promises
  deadlines p hp hk d hd e he ht t hdue hlt := by
    change t < sh.now + 1 at hlt
    by_cases hn : t < sh.now
    · exact h.deadlines p hp hk d hd e he ht t hdue hn
    · have : t = sh.now := by omega
      subst this
      change holds d.done (e.message, asPast (sh.sent.filter (·.time ≤ sh.now)), ()) = true
      rw [List.filter_eq_self.2 fun o ho => by simpa using (h.fits o ho).2.1]
      exact met_done hd (met p hp hk) he ht hdue

theorem SharedKnown.start (peers : List (Peer ts)) (now : Int) :
    SharedKnown peers { now, step := 0, sent := [] } :=
  ⟨nofun, .nil, nofun, fun _ _ _ _ _ _ _ _ => nofun, fun _ _ _ _ _ => nofun⟩

/-! ## What a service has is kept -/

variable {s : Service ts} {others : List (Peer ts)} {v : View ts}

/-- What can happen next as far as the others are concerned: one of them acts, and keeps its promises if
it is one that keeps its word. -/
def Fair (others : List (Peer ts)) (v : View ts) : Move s → Prop
  | .other p ms => ∃ q, q ∈ others ∧ q.party = p ∧ (q.keeps = true → brokenBySaying p v.toShared ms = [])
  | _ => True

/-- The others that keep their word meet what falls due as the clock leaves this instant. -/
def Meets (others : List (Peer ts)) (v : View ts) : Move s → Prop
  | .clock => ∀ q, q ∈ others → q.keeps = true → missed q.party v.toShared 1 = []
  | _ => True

/-- The service among the parties. It keeps its own word: that is what is being shown, step by step. -/
abbrev withSelf (s : Service ts) (others : List (Peer ts)) : List (Peer ts) := ⟨s.party, true⟩ :: others

theorem brokenNow_nil {m : Move s} (h : broken s v m = []) : brokenNow s (after v m) = [] := by
  cases m with
  | own a => exact (List.append_eq_nil_iff.1 h).1
  | other p ms => exact h
  | clock => exact (List.append_eq_nil_iff.1 h).1

private theorem now_nil (h : brokenNow s v = []) :
    fail s.always (v.data, v.ownPast, ()) = [] ∧ tooLate s v = [] := by
  simpa only [brokenNow, List.append_eq_nil_iff, List.map_eq_nil_iff] using h

theorem known_start (now : Int) (h : brokenNow s (start s now) = []) :
    Known s (withSelf s others) (start s now) where
  shared := .start _ now
  data := (start_fits s now).data
  events := nofun
  heard k h := by simp [Meaning.start] at h
  arrived _ _ _ _ _ := nofun
  always := (now_nil h).1
  rows := (now_nil h).2

/-- **A step in which the service breaks nothing leaves what is known.** -/
theorem Known.step (h : Known s (withSelf s others) v) {m : Move s} (hc : can v m = true)
    (fair : Fair others v m) (meets : Meets others v m) (hb : broken s v m = []) :
    Known s (withSelf s others) (after v m) := by
  have fits := after_fits h.fits hc
  have now := now_nil (brokenNow_nil hb)
  cases m with
  | own a =>
    have kept : brokenBySaying s.party v.toShared (a.says v) = [] := by
      simp only [broken, List.append_eq_nil_iff] at hb; exact hb.2.1.1
    have more : ∀ k, v.heard.contains k = true → (a.own v).heard.contains k = true := fun k hk => by
      cases a with
      | hear i key => simp only [Act.own, Std.HashSet.contains_insert, hk, Bool.or_true]
      | _ => exact hk
    refine ⟨h.shared.say (q := ⟨s.party, true⟩) (by simp) (says_canSay h.fits hc) (fun _ => kept), fits.data,
      fits.events, fun k hk => ?_, fun i hi n hn e he ht => ?_, now.1, now.2⟩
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
      fun i hi n hn e he ht => ?_, now.1, now.2⟩
    · change k.2.1 < v.step + 1; have := h.heard k hk; omega
    · change v.heard.contains e.key = true ∨ v.now ≤ e.time + n
      rcases List.mem_append.1 he with he | he
      · right; have := (mem_leaving he).2.1; omega
      · exact h.arrived i hi n hn e he ht
  | clock =>
    refine ⟨h.shared.wait fun p hp hk => ?_, fits.data, fits.events, h.heard, fun i hi n hn e he ht => ?_,
      now.1, now.2⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · simp only [broken, brokenByWaiting, List.append_eq_nil_iff] at hb; exact hb.2.1
      · exact meets p hp hk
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
