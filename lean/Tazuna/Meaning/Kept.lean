import Tazuna.Meaning.Alone

/-! What is true of every state that a run leads to, whatever the rules say: each value is of its type,
each id in it was made in an earlier step or comes from outside, nothing sent is later than now, and no
two messages have one name. -/

namespace Tazuna.Core

/-- A value of the type whose ids were all made before this step, or outside. -/
structure Val.Fits (step : Int) (t : Ty) (v : Val) : Prop where
  has : Val.Has t v
  old : v.old step t = true

theorem Val.Fits.mono {t : Ty} {v : Val} {n m : Int} (h : v.Fits n t) (hm : n ≤ m) : v.Fits m t :=
  ⟨h.has, old_mono hm h.old⟩

/-- The values a term is given all fit. -/
structure EnvFits (step : Int) {ts : List Ty} (e : Env Run ts) : Prop where
  has : EnvHas e
  old : EnvOld step e

theorem EnvFits.nil {n : Int} : EnvFits (ts := []) n PUnit.unit := ⟨trivial, trivial⟩

theorem EnvFits.cons {n : Int} {t : Ty} {ts : List Ty} {v : Val} {e : Env Run ts} (h : v.Fits n t)
    (he : EnvFits n e) : EnvFits (ts := t :: ts) n (v, e) := ⟨⟨h.has, he.has⟩, ⟨h.old, he.old⟩⟩

theorem run_fits {n : Int} {ctx : List Ty} {t : Ty} (x : Term ctx t) {e : Env Run ctx}
    (h : EnvFits n e) : (run x e).Fits n t := ⟨run_has x h.has, run_old x h.has h.old⟩

theorem elems_fit {n : Int} {a : Ty} {v : Val} (h : v.Fits n (.list a)) :
    ∀ x, x ∈ v.elems → x.Fits n a := fun x hx => ⟨elems_has h.has x hx, elems_old h.old x hx⟩

theorem items_fit {n : Int} {a : Ty} {v : Val} (h : v.Fits n (.bag a)) :
    ∀ x, x ∈ v.items → x.Fits n a := fun x hx => ⟨items_has h.has x hx, items_old h.old x hx⟩

/-- A record of two. -/
theorem pair_fits {n : Int} {name : String} {l₁ l₂ : Option String} {a b : Ty} {x y : Val}
    (hx : x.Fits n a) (hy : y.Fits n b) :
    (Val.con 0 [x, y]).Fits n (.record name (.cons l₁ a (.cons l₂ b .nil))) :=
  ⟨by simpa [Val.Has, Val.HasCtors, Val.HasFields] using ⟨hx.has, hy.has⟩,
    by simpa [Val.old, Val.oldCtor, Val.oldFields] using ⟨hx.old, hy.old⟩⟩

end Tazuna.Core

namespace Tazuna.Meaning

open Tazuna.Core

variable {ts : Topics} {s : Service ts} {v : View ts}

structure Fits (s : Service ts) (v : View ts) : Prop where
  data : v.data.Fits v.step s.data
  events : ∀ e, e ∈ v.events → e.message.Fits v.step s.event ∧ e.time ≤ v.now
  sent : ∀ e, e ∈ v.sent → e.message.Fits v.step (ts.message e.topic) ∧ e.time ≤ v.now ∧ e.step < v.step
  apart : v.sent.Pairwise fun a b => a.key ≠ b.key

private theorem stepVal_fits (sh : Shared ts) : sh.stepVal.Fits (sh.step + 1) .step :=
  pair_fits ⟨by simp [Val.Has], by simp [Val.old]⟩ ⟨by simp [Val.Has], by simp [Val.old]; omega⟩

private theorem dueRow_fits {data event : Ty} {t : Timer data event} {d key : Val} {r : Due} {n : Int}
    (hd : d.Fits n data) (h : dueRow t d key = some r) : r.key.Fits n t.key ∧ r.value.Fits n t.value := by
  have hr := List.mem_of_find?_eq_some h
  unfold dueRows at hr
  obtain ⟨⟨k, x⟩, hm, hx⟩ := List.mem_filterMap.1 hr
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hx
  have ht := run_fits t.rows (.cons hd .nil)
  have h1 := rows_has ht.has
  have h2 := rows_old ht.old (k, x) hm
  exact ⟨⟨h1.key _ hm, h2.1⟩, ⟨h1.value _ hm, h2.2⟩⟩

/-- The events of an act are values of the event type, and their new ids are of this step. -/
theorem events_fit (h : Fits s v) {a : Act s} (hc : a.can v = true) :
    ∀ e, e ∈ (a.outcome v).events → e.Fits (v.step + 1) s.event := by
  have hd : v.data.Fits (v.step + 1) s.data := h.data.mono (by omega)
  have hs := stepVal_fits v.toShared
  cases a with
  | command c ask =>
    simp only [Act.can, Bool.and_eq_true] at hc
    have ha : ask.Fits (v.step + 1) (.ask s.commands[c].caller s.commands[c].payload) :=
      ⟨belongs_iff.1 hc.1.1, old_mono (by omega) hc.1.2⟩
    have hr := run_fits (s.commands[c].events.term Answer.term) (.cons hd (.cons ha (.cons hs .nil)))
    simp only [Act.outcome]
    split
    · rename_i evs he
      rw [he] at hr
      refine elems_fit ⟨?_, ?_⟩
      · simpa [Val.Has, Val.HasCtors, Val.HasFields] using hr.has
      · simpa [Val.old, Val.oldCtor, Val.oldFields] using hr.old
    · exact nofun
    · exact nofun
  | arrival i key =>
    simp only [Act.can, Option.any_eq_true, beq_iff_eq] at hc
    obtain ⟨e, he, ht⟩ := hc
    have hm := (h.sent e (List.mem_of_find?_eq_some he)).1.mono (m := v.step + 1) (by omega)
    rw [ht] at hm
    simp only [Act.outcome, he]
    exact elems_fit (run_fits _ (.cons hd (.cons hm (.cons hs .nil))))
  | timer i key =>
    simp only [Act.can, Option.any_eq_true] at hc
    obtain ⟨r, hr, _⟩ := hc
    have hf := dueRow_fits hd hr
    simp only [Act.outcome, hr]
    exact elems_fit (run_fits _ (.cons hd (.cons (pair_fits hf.1 hf.2) (.cons hs .nil))))

/-- What a service says it can say: its own topics, values that fit. -/
theorem says_canSay (h : Fits s v) {a : Act s} (hc : a.can v = true) :
    canSay s.party v.toShared (a.says v) = true := by
  unfold canSay
  refine List.all_eq_true.2 fun (t, m) hm => ?_
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨o, ho, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨m, hi, hx⟩ := List.mem_map.1 hm
  cases hx
  have hf := items_fit (run_fits o.messages (.cons (events_fit h hc e he) .nil)) m hi
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  exact ⟨⟨⟨_, List.mem_map.2 ⟨o, ho, rfl⟩, rfl⟩, belongs_iff.2 hf.has⟩, hf.old⟩

/-! ## Each step keeps it -/

private theorem mem_leaving {sh : Shared ts} {ms : List (ts.One × Val)} {e : Entry ts}
    (h : e ∈ sh.leaving ms) : (e.topic, e.message) ∈ ms ∧ e.time = sh.now ∧ e.step = sh.step := by
  obtain ⟨⟨⟨t, m⟩, i⟩, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨List.fst_mem_of_mem_zipIdx hm, rfl, rfl⟩

private theorem leaving_apart (sh : Shared ts) (ms : List (ts.One × Val)) :
    (sh.leaving ms).Pairwise fun a b => a.key ≠ b.key := by
  unfold Shared.leaving
  rw [List.pairwise_map]
  have : (ms.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]; exact List.nodup_range'
  rw [List.Nodup, List.pairwise_map] at this
  exact this.imp fun h he => h (by simpa [Entry.key] using congrArg (·.2.2) he)

private theorem say_fits {p : Party ts} {ms : List (ts.One × Val)} (h : Fits s v)
    (hs : canSay p v.toShared ms = true) :
    (∀ e, e ∈ (v.toShared.say ms).sent → e.message.Fits (v.step + 1) (ts.message e.topic) ∧
      e.time ≤ v.now ∧ e.step < v.step + 1) ∧
    (v.toShared.say ms).sent.Pairwise fun a b => a.key ≠ b.key := by
  constructor
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨hm, ht, hn⟩ := mem_leaving he
      have := List.all_eq_true.1 hs _ hm
      simp only [Bool.and_eq_true] at this
      exact ⟨⟨belongs_iff.1 this.1.2, this.2⟩, by omega, by omega⟩
    · obtain ⟨hf, ht, hn⟩ := h.sent e he
      exact ⟨hf.mono (by omega), ht, by omega⟩
  · refine List.pairwise_append.2 ⟨leaving_apart _ _, h.apart, fun a ha b hb he => ?_⟩
    have h₁ := (mem_leaving ha).2.2
    have h₂ := (h.sent b hb).2.2
    have : a.step = b.step := congrArg (·.2.1) he
    omega

private theorem applied_fits {n : Int} : ∀ (es : List Val) {d : Val}, d.Fits n s.data →
    (∀ e, e ∈ es → e.Fits n s.event) → (es.foldl (fun d e => run s.apply (d, e, ())) d).Fits n s.data
  | [], _, h, _ => h
  | e :: es, _, h, he => applied_fits es (run_fits s.apply (.cons h (.cons (he e (by simp)) .nil)))
      fun x hx => he x (by simp [hx])

theorem start_fits (s : Service ts) (now : Int) : Fits s (start s now) :=
  ⟨run_fits s.start .nil, nofun, nofun, .nil⟩

theorem after_fits (h : Fits s v) {m : Move s} (hc : can v m = true) : Fits s (after v m) := by
  have up : v.step ≤ v.step + 1 := by omega
  cases m with
  | own a =>
    have hs := say_fits h (says_canSay h hc)
    have he := events_fit h hc
    refine ⟨applied_fits _ (h.data.mono up) he, fun e hm => ?_, hs.1, hs.2⟩
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
      exact ⟨he x hx, Int.le_refl _⟩
    · exact ⟨(h.events e hm).1.mono up, (h.events e hm).2⟩
  | other p ms =>
    have hs := say_fits h hc
    exact ⟨h.data.mono up,
      fun e hm => ⟨(h.events e hm).1.mono up, (h.events e hm).2⟩, hs.1, hs.2⟩
  | clock =>
    refine ⟨h.data, fun e hm => ⟨(h.events e hm).1, ?_⟩, fun e hm => ⟨(h.sent e hm).1, ?_, (h.sent e hm).2.2⟩,
      h.apart⟩
    · have := (h.events e hm).2; simp only [after, View.wait, Shared.wait]; omega
    · have := (h.sent e hm).2.1; simp only [after, View.wait, Shared.wait]; omega

/-- What fits at the start fits for ever. -/
theorem Reached.fits {others : List (Party ts)} (h : Reached s others v) : Fits s v := by
  induction h with
  | start now => exact start_fits s now
  | step _ next _ ih => exact after_fits ih next.can

/-- No id that was there before a step is one that the step makes. -/
theorem new_id_is_new {n : Int} {label : Gleam.Str} : ¬ (Val.id (.made n label)).Fits n .id := fun h => by
  have := h.old
  simp [Val.old] at this

end Tazuna.Meaning
