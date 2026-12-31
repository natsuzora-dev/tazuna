import Next.Meaning.Kept

/-! **Time can always go on.** The clock waits for what must happen in an instant. If that never ended,
no later moment would be reached and every deadline would hold for nothing. In a service that is right
alone it ends: from any state of a run, finitely many of its own acts let the clock move.

Two things carry it. No message has to arrive in the instant it was sent, so hearing does not feed
hearing in one instant. And each firing takes one row away and puts only rows that are due later: that is
`goesOn`, which a service that is right alone never breaks. -/

namespace Tazuna.Meaning

open Tazuna.Core

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

/-- A limit on when messages arrive is never zero. `Check` refuses one that is. -/
def Delays (s : Service ts) : Prop := ∀ h, h ∈ s.hears → h.lateBy ≠ .atMost 0

/-- What a service does while the clock stands still. -/
inductive Acts (s : Service ts) : View ts → View ts → Prop where
  | none {v} : Acts s v v
  | act {v w : View ts} (a : Act s) : a.can v = true → Acts s (after v (.own a)) w → Acts s v w

theorem Acts.trans {u v w : View ts} (h : Acts s u v) (h' : Acts s v w) : Acts s u w := by
  induction h with
  | none => exact h'
  | act a hc _ ih => exact .act a hc (ih h')

theorem Acts.now {v w : View ts} (h : Acts s v w) : w.now = v.now := by
  induction h with
  | none => rfl
  | act _ _ _ ih => exact ih

theorem Acts.reached {v w : View ts} (h : Acts s v w) (r : Reached s others v) : Reached s others w := by
  induction h with
  | none => exact r
  | act a hc _ ih => exact ih (.step r ⟨hc, trivial, trivial⟩ trivial)

/-! ## Messages first -/

/-- The message must reach the service in this instant. -/
private def dueToHear (s : Service ts) (v : View ts) (e : Entry ts) : Bool :=
  !v.heard.contains e.key && s.hears.any fun h => e.topic == h.topic && match h.lateBy with
    | .atMost ms => e.time + ms ≤ v.now
    | .noLimit => false

private def toHear (s : Service ts) (v : View ts) : List (Entry ts) := v.sent.filter (dueToHear s v)

private theorem new_not_due (hd : Delays s) {v w : View ts} {ms : List (ts.One × Val)} (hn : w.now = v.now) :
    (v.toShared.leaving ms).filter (dueToHear s w) = [] := by
  refine List.filter_eq_nil_iff.2 fun e he => ?_
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
  intro h
  simp only [dueToHear, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨_, h, hh, _, ht⟩ := h
  have := hd h hh
  generalize h.lateBy = late at ht this
  split at ht
  · rename_i ms
    have : ms ≠ 0 := fun h0 => this (by rw [h0])
    simp only [decide_eq_true_eq, hn] at ht
    omega
  · cases ht

private theorem find_mem {v : View ts} (hf : Fits s v) {e : Entry ts} (he : e ∈ v.sent) :
    v.find e.key = some e := by
  unfold Shared.find
  have hp := hf.apart
  revert he hp
  induction v.sent with
  | nil => exact nofun
  | cons x xs ih =>
    intro he hp
    rcases List.mem_cons.1 he with rfl | he
    · simp
    · have := (List.pairwise_cons.1 hp).1 e he
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih he (List.pairwise_cons.1 hp).2

private theorem hear_all (hd : Delays s) : ∀ (n : Nat) {v : View ts}, Reached s others v →
    (toHear s v).length = n → ∃ w, Acts s v w ∧ toHear s w = [] := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro v r hn
    cases hl : toHear s v with
    | nil => exact ⟨v, .none, hl⟩
    | cons e es =>
      have he : e ∈ toHear s v := by rw [hl]; simp
      obtain ⟨hs, hdue⟩ := List.mem_filter.1 he
      simp only [dueToHear, Bool.and_eq_true, List.any_eq_true] at hdue
      obtain ⟨hnew, h, hh, ht, _⟩ := hdue
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hh
      let a : Act s := .hear ⟨i, hi⟩ e.key
      have hc : a.can v = true := by simp only [a, Act.can, find_mem r.fits hs]; exact ht
      have less : (toHear s (after v (.own a))).length < n := by
        have rest : toHear s (after v (.own a)) = (toHear s v).filter fun x => !(e.key == x.key) := by
          show ((v.toShared.leaving _) ++ v.sent).filter _ = _
          rw [List.filter_append, new_not_due hd (v := v) (w := after v (.own a)) rfl,
            List.nil_append, toHear,
            List.filter_filter]
          refine List.filter_congr fun x _ => ?_
          simp only [dueToHear, after, a, Act.own, Std.HashSet.contains_insert, Bool.not_or, Bool.and_assoc]
          rfl
        rw [rest, ← hn]
        exact List.length_filter_lt_length_iff_exists.2 ⟨e, he, by simp⟩
      obtain ⟨w, hw, hw'⟩ := ih _ less (.step (m := .own a) r ⟨hc, trivial, trivial⟩ trivial) rfl
      exact ⟨w, .act a hc hw, hw'⟩

/-! ## Then timers -/

private theorem dueRows_mem {data event : Ty} {t : Timer data event} {d : Val} {r : Due}
    (h : r ∈ dueRows t d) : (r.key, r.value) ∈ (run t.rows (d, ())).rows ∧
      instantOf (run t.due (r.value, ())) = some r.time := by
  obtain ⟨⟨k, x⟩, hm, hx⟩ := List.mem_filterMap.1 h
  obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact ⟨hm, hi⟩

private theorem rows_ok {data event : Ty} (t : Timer data event) {d : Val} (hd : Val.Has data d) :
    Rows t.key t.value (run t.rows (d, ())).rows :=
  rows_has (run_has t.rows (e := (d, ())) ⟨hd, trivial⟩)

private theorem dueRows_nodup {data event : Ty} {t : Timer data event} {d : Val}
    (hd : Val.Has data d) : ((dueRows t d).map (·.key)).Nodup := by
  have h := (rows_ok t hd).apart
  unfold dueRows
  unfold List.Nodup at *
  rw [List.pairwise_map] at *
  refine List.pairwise_filterMap.2 (h.imp fun {a b} hne x hx y hy => ?_)
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hy
  exact hne

private theorem key_simple {data event : Ty} {t : Timer data event} {d : Val} (hd : Val.Has data d) :
    t.key.simple = true := (rows_ok t hd).simple

private theorem key_has {data event : Ty} {t : Timer data event} {d : Val} (hd : Val.Has data d) {r : Due}
    (h : r ∈ dueRows t d) : Val.Has t.key r.key :=
  (rows_ok t hd).key _ (dueRows_mem h).1

private theorem same_key : ∀ {l : List Due}, (l.map (·.key)).Nodup → ∀ {a b : Due}, a ∈ l → b ∈ l →
    b.key = a.key → a = b
  | x :: xs, h, a, b, ha, hb, hk => by
      have ⟨hx, hs⟩ := List.nodup_cons.1 h
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exact absurd (List.mem_map.2 ⟨b, hb', hk⟩) hx
      · exact absurd (List.mem_map.2 ⟨a, ha', hk.symm⟩ : b.key ∈ xs.map (·.key)) hx
      · exact same_key hs ha' hb' hk

/-- The row that a key finds is the one with that key. -/
private theorem dueRow_iff {data event : Ty} {t : Timer data event} {d : Val} (hd : Val.Has data d)
    {k : Val} (hk : Val.Has t.key k) {r : Due} : dueRow t d k = some r ↔ r ∈ dueRows t d ∧ r.key = k := by
  constructor
  · intro h
    have hm := List.mem_of_find?_eq_some h
    have := List.find?_some (p := fun r : Due => Val.eqvAt t.key k r.key) h
    exact ⟨hm, ((eqvAt_iff (key_simple hd) hk (key_has hd hm)).1 this).symm⟩
  · rintro ⟨hm, rfl⟩
    cases h : dueRow t d r.key with
    | none =>
      have := List.find?_eq_none.1 h r hm
      exact absurd ((eqvAt_iff (key_simple hd) hk hk).2 rfl) this
    | some q =>
      have hq := List.mem_of_find?_eq_some h
      have hk' := (eqvAt_iff (key_simple hd) hk (key_has hd hq)).1
        (List.find?_some (p := fun x : Due => Val.eqvAt t.key r.key x.key) h)
      rw [same_key (dueRows_nodup hd) hq hm hk']

/-- The rows that must fire by this time, each by its timer and its key. -/
private def rowsBy (s : Service ts) (d : Val) (time : Int) : List (Fin s.timers.length × Val) :=
  (List.finRange s.timers.length).flatMap fun j =>
    if isLimited s.timers[j] then ((dueRows s.timers[j] d).filter (·.time ≤ time)).map (j, ·.key) else []

private theorem mem_rowsBy {d : Val} {time : Int} {j : Fin s.timers.length} {k : Val} :
    (j, k) ∈ rowsBy s d time ↔ isLimited s.timers[j] = true ∧
      ∃ r, r ∈ dueRows s.timers[j] d ∧ r.time ≤ time ∧ r.key = k := by
  simp only [rowsBy, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split at hi
    · rename_i hl
      obtain ⟨r, hr, he⟩ := List.mem_map.1 hi
      cases he
      have := List.mem_filter.1 hr
      exact ⟨hl, r, this.1, of_decide_eq_true this.2, rfl⟩
    · cases hi
  · rintro ⟨hl, r, hr, ht, rfl⟩
    exact ⟨j, by rw [ite_eq_left hl]; exact List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, decide_eq_true ht⟩, rfl⟩⟩

private theorem rowsBy_nodup {d : Val} (hd : Val.Has s.data d) (time : Int) : (rowsBy s d time).Nodup := by
  unfold rowsBy List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro j _
    split
    · rw [List.pairwise_map]
      have := dueRows_nodup (t := s.timers[j]) hd
      rw [List.Nodup, List.pairwise_map] at this
      exact (this.filter _).imp fun h he => h (congrArg Prod.snd he)
    · exact .nil
  · refine (List.nodup_finRange _).imp fun {i j} hij x hx y hy he => hij ?_
    subst he
    split at hx <;> split at hy <;> try contradiction
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, h⟩ := List.mem_map.1 hy
    exact (congrArg Prod.fst h).symm

/-- A firing that goes on, at a row that nothing is due before, leaves fewer rows due by its time. -/
private theorem firings_less {d d' : Val} (hd : Val.Has s.data d) (hd' : Val.Has s.data d')
    {now : Int} {j : Fin s.timers.length} {f : Due} (hl : isLimited s.timers[j] = true)
    (hf : f ∈ dueRows s.timers[j] d) (hn : f.time ≤ now) (go : goesOn s d d' now j f.key = true) :
    (rowsBy s d' f.time).length < (rowsBy s d f.time).length := by
  classical
  have hfound := (dueRow_iff hd (key_has hd hf)).2 ⟨hf, rfl⟩
  simp only [goesOn, hfound, Option.all_some, List.all_eq_true] at go
  refine Nat.lt_of_le_of_lt ((rowsBy_nodup hd' _).length_le_of_subset
    (l₂ := (rowsBy s d f.time).filter (· ≠ (j, f.key))) ?_)
    (List.length_filter_lt_length_iff_exists.2 ⟨(j, f.key), mem_rowsBy.2 ⟨hl, f, hf, Int.le_refl _, rfl⟩, by simp⟩)
  rintro ⟨i, k⟩ hm
  obtain ⟨hi, r, hr, ht, rfl⟩ := mem_rowsBy.1 hm
  have := go i (List.mem_finRange _)
  rw [hi, Bool.not_true, Bool.false_or, List.all_eq_true] at this
  have := this r hr
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, Bool.and_eq_true,
    Option.any_eq_true] at this
  rcases this with (h | h) | ⟨hne, b, hb, hbt⟩
  · omega
  · omega
  · obtain ⟨hb, hk⟩ := (dueRow_iff hd (key_has hd' hr)).1 hb
    have hbt := eq_of_beq hbt
    refine List.mem_filter.2 ⟨mem_rowsBy.2 ⟨hi, b, hb, by omega, hk⟩, decide_eq_true fun he => ?_⟩
    obtain ⟨rfl, hk'⟩ := Prod.mk.injEq .. ▸ he
    rw [(eqvAt_iff (key_simple hd) (key_has hd hf) (key_has hd' hr)).2 hk'.symm] at hne
    simp at hne

private theorem toHear_fire (hd : Delays s) {v : View ts} {j : Fin s.timers.length} {k : Val}
    (h : toHear s v = []) : toHear s (after v (.own (.fire (s := s) j k))) = [] := by
  show ((v.toShared.leaving _) ++ v.sent).filter _ = _
  rw [List.filter_append, new_not_due hd (v := v) (w := after v (.own (.fire (s := s) j k))) rfl,
    List.nil_append]
  exact h

private theorem goes_of_right (right : RightAlone s others) {v : View ts} (r : Reached s others v)
    {j : Fin s.timers.length} {k : Val} (hc : (Act.fire (s := s) j k).can v = true)
    (hl : isLimited s.timers[j] = true) :
    goesOn s v.data (after v (.own (.fire (s := s) j k))).data v.now j k = true := by
  have := right.step v (.own (.fire j k)) r ⟨hc, trivial, trivial⟩
  simp only [broken, List.append_eq_nil_iff, brokenTime, hl, Bool.not_true, Bool.false_or] at this
  have := this.2.2
  split at this
  · assumption
  · cases this

/-- With nothing due before `time`, the rows of `time` can all be fired. -/
private theorem fire_at (right : RightAlone s others) (hd : Delays s) (time : Int) : ∀ (n : Nat)
    {v : View ts}, Reached s others v → toHear s v = [] → time ≤ v.now → rowsBy s v.data (time - 1) = [] →
    (rowsBy s v.data time).length = n →
    ∃ w, Acts s v w ∧ toHear s w = [] ∧ rowsBy s w.data time = [] := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro v r hh ht hb hn
    cases hl : rowsBy s v.data time with
    | nil => exact ⟨v, .none, hh, hl⟩
    | cons x xs =>
      obtain ⟨j, k⟩ := x
      obtain ⟨hj, f, hf, hft, rfl⟩ := mem_rowsBy.1 (show (j, k) ∈ rowsBy s v.data time by rw [hl]; simp)
      have hat : f.time = time := by
        by_cases h : f.time ≤ time - 1
        · have := mem_rowsBy.2 ⟨hj, f, hf, h, rfl⟩
          rw [hb] at this; cases this
        · omega
      have typed := r.fits.data.has
      have hc : (Act.fire (s := s) j f.key).can v = true := by
        simp only [Act.can, (dueRow_iff typed (key_has typed hf)).2 ⟨hf, rfl⟩, Option.any_some]
        exact decide_eq_true (by omega)
      have r' : Reached s others (after v (.own (.fire j f.key))) := .step r ⟨hc, trivial, trivial⟩ trivial
      have go := goes_of_right right r hc hj
      have less := firings_less typed r'.fits.data.has hj hf (by omega) go
      rw [hat, hn] at less
      have below : rowsBy s (after v (.own (.fire (s := s) j f.key))).data (time - 1) = [] := by
        refine List.eq_nil_iff_forall_not_mem.2 fun (i, k) hm => ?_
        obtain ⟨hi, q, hq, hqt, rfl⟩ := mem_rowsBy.1 hm
        simp only [goesOn, (dueRow_iff typed (key_has typed hf)).2 ⟨hf, rfl⟩, Option.all_some,
          List.all_eq_true] at go
        have := go i (List.mem_finRange _)
        rw [hi, Bool.not_true, Bool.false_or, List.all_eq_true] at this
        have := this q hq
        rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, Bool.and_eq_true,
          Option.any_eq_true] at this
        rcases this with (h | h) | ⟨_, b, hb', hbt⟩
        · omega
        · omega
        · obtain ⟨hb', hk⟩ := (dueRow_iff typed (key_has r'.fits.data.has hq)).1 hb'
          have hbt := eq_of_beq hbt
          have := mem_rowsBy.2 ⟨hi, b, hb', (by omega : b.time ≤ time - 1), hk⟩
          rw [hb] at this; cases this
      obtain ⟨w, hw, h⟩ := ih _ less r' (toHear_fire hd hh) ht below rfl
      exact ⟨w, .act _ hc hw, h⟩

private theorem fire_all (right : RightAlone s others) (hd : Delays s) : ∀ (n : Nat) {v : View ts},
    Reached s others v → toHear s v = [] → rowsBy s v.data (v.now - n) = [] →
    ∃ w, Acts s v w ∧ toHear s w = [] ∧ rowsBy s w.data w.now = [] := by
  intro n
  induction n with
  | zero => exact fun {v} _ hh hb => ⟨v, .none, hh, by simpa using hb⟩
  | succ n ih =>
    intro v r hh hb
    obtain ⟨w, hw, hh', hb'⟩ := fire_at right hd (v.now - n) _ r hh (by omega)
      (by rw [← hb]; congr 1; omega) rfl
    obtain ⟨u, hu, h⟩ := ih (hw.reached r) hh' (by rw [hw.now]; exact hb')
    exact ⟨u, hw.trans hu, h⟩

/-- There is a time before which nothing is due. -/
private theorem nothing_before (d : Val) (now : Int) : ∃ n : Nat, rowsBy s d (now - n) = [] := by
  have : ∀ l : List Int, ∃ n : Nat, ∀ x, x ∈ l → now - n < x := by
    intro l
    induction l with
    | nil => exact ⟨0, nofun⟩
    | cons y ys ih =>
      obtain ⟨n, h⟩ := ih
      refine ⟨n + (now - y).toNat + 1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := h x hx; omega
  obtain ⟨n, h⟩ := this
    ((List.finRange s.timers.length).flatMap fun j => (dueRows s.timers[j] d).map (·.time))
  refine ⟨n, List.eq_nil_iff_forall_not_mem.2 fun (j, k) hm => ?_⟩
  obtain ⟨_, r, hr, ht, _⟩ := mem_rowsBy.1 hm
  have := h r.time (List.mem_flatMap.2 ⟨j, List.mem_finRange _, List.mem_map.2 ⟨r, hr, rfl⟩⟩)
  omega

/-- **From any state of a run, a service that is right alone can let the clock go on**, by finitely many
acts of its own in that instant. -/
theorem time_goes_on (right : RightAlone s others) (delays : Delays s) {v : View ts}
    (r : Reached s others v) : ∃ w, Acts s v w ∧ can w (.clock (s := s)) = true := by
  obtain ⟨u, hu, hh⟩ := hear_all delays _ r rfl
  obtain ⟨n, hn⟩ := nothing_before (s := s) u.data u.now
  obtain ⟨w, hw, hh, hb⟩ := fire_all right delays n (hu.reached r) hh hn
  refine ⟨w, hu.trans hw, List.all_eq_true.2 fun x hx => decide_eq_true ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨h, hm, hx⟩ := List.mem_flatMap.1 hx
    unfold lastArrivals at hx
    split at hx
    · rename_i ms hl
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨he, hp⟩ := List.mem_filter.1 he
      rw [Bool.and_eq_true] at hp
      refine Int.not_lt.1 fun hlt => ?_
      have : e ∈ toHear s w := List.mem_filter.2 ⟨he, by
        rw [dueToHear, hp.2, Bool.true_and, List.any_eq_true]
        refine ⟨h, hm, ?_⟩
        rw [hp.1, hl]
        exact decide_eq_true (by omega)⟩
      rw [hh] at this; cases this
    · cases hx
  · obtain ⟨t, hm, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    unfold lastFirings at hx
    split at hx
    · rename_i ms hl
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      refine Int.not_lt.1 fun hlt => ?_
      have := mem_rowsBy (s := s) (j := ⟨i, hi⟩).2 ⟨by
        show (match s.timers[i].lateBy with | .atMost _ => true | .noLimit => false) = true
        rw [hl], q, hq, (by omega : q.time ≤ w.now), rfl⟩
      rw [hb] at this; cases this
    · cases hx

end Tazuna.Meaning
