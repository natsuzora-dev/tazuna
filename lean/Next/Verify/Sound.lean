import Next.Verify.Run

/-! What it means that a trace passes: it tells of a run that the spec has, in which no judged rule is
broken. -/

namespace Tazuna.Verify

open Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Change

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

/-- With these names or more, the rest of the trace tells of a run from here on that breaks no judged rule. -/
def GoesOn (w : Way s others) (items : List Item) : Prop :=
  ∃ (m : w.names.More) (turns : List (Turn s others)), Tells m.1.made w.seen w.view items turns ∧
    ∀ a : After ts, a.view = w.view → ∃ b, play a turns = some b ∧
      ∀ x, x ∈ b.mine → x ∈ a.mine ∨ x ∈ notJudged s others

private theorem fits_answers {n : Names} {now : Int} {i : Item} {e : Expected ts s.event} {data : Unit → Val}
    {ns : List n.More} {g : Bool} (h : fits (s := s) n now i e data = .ok (ns, g)) {m : n.More} (hm : m ∈ ns) :
    answers m.1.made e (i.outs.map (·.2)) = true := by
  unfold fits at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact (List.mem_filter.1 hm).2

private theorem goesOn_turn {w w' : Way s others} {i : Item} {is : List Item} {e : Expected ts s.event}
    {t : Turn s others} {b : After ts} (hm : meansOf w.names.made s others w.seen w.view i.what = .ok (some t, e))
    (more : Knows w.names.made w'.names.made) (ha : answers w'.names.made e (i.outs.map (·.2)) = true)
    (hp : t.play w.view = some b) (hv : b.view = w'.view) (hs : w'.seen = seeing w.seen w.view i.what t)
    (hb : ∀ x, x ∈ b.mine → x ∈ notJudged s others) (h : GoesOn w' is) : GoesOn w (i :: is) := by
  obtain ⟨m, turns, tells, plays⟩ := h
  have all : Knows w.names.made m.1.made := fun a j hj => m.2 a j (more a j hj)
  refine ⟨⟨m.1, all⟩, t :: turns, ⟨some t, e, meansOf_more all hm, answers_more m.2 ha, turns, b, rfl, hp, ?_⟩, ?_⟩
  · rw [hv, ← hs]; exact tells
  · intro a hav
    obtain ⟨c, hc, hx⟩ := plays { b with mine := a.mine ++ b.mine, theirs := a.theirs ++ b.theirs } hv
    refine ⟨c, ?_, fun x hxc => ?_⟩
    · simp only [play, hav, hp, Option.bind_eq_bind, Option.bind_some]; exact hc
    · rcases hx x hxc with h | h
      · exact (List.mem_append.1 h).imp_right (hb x)
      · exact .inr h

private theorem nil_judges {told broken : List Target} (h : Judges s others told broken) (h0 : told = []) :
    ∀ x, x ∈ broken → x ∈ notJudged s others := fun x hx => by
  rcases h.all x hx with h | h
  · rw [h0] at h; cases h
  · exact h

private theorem own_goesOn {rules : Rules s others} {w w' : Way s others} {i : Item} {is : List Item}
    {a : Act s} {e : Expected ts s.event} {ws : List (Way s others)} {g : Bool}
    (hm : meansOf w.names.made s others w.seen w.view i.what = .ok (some (.own a), e))
    (h : w.take rules i (.own a) e = .ok (ws, g)) (hw : w' ∈ ws) (on : GoesOn w' is) : GoesOn w (i :: is) := by
  unfold Way.take at h
  dsimp only at h
  split at h
  · rename_i hc
    split at h
    · cases h
    · rename_i hf
      split at h
      · rename_i hb
        cases h
        obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hw
        exact goesOn_turn (b := { view := after w.view (.own a), mine := broken s w.view (.own a) }) hm n.2
          (fits_answers hf hn) (congrArg (Option.map _) (ite_eq_left hc)) rfl rfl (nil_judges (own_judges rules w.holds a)
            (by rw [← w.kept.val_eq, ← (w.kept.next (own_grows a)).val_eq]; exact hb)) on
      · cases h
  · cases h

private theorem other_goesOn {rules : Rules s others} {w w' : Way s others} {i : Item} {is : List Item}
    {p : Fin others.length} {ms : List (ts.One × Val)} {e : Expected ts s.event} {ws : List (Way s others)} {g : Bool}
    (hm : meansOf w.names.made s others w.seen w.view i.what = .ok (some (.other p ms), e))
    (h : w.take rules i (.other p ms) e = .ok (ws, g)) (hw : w' ∈ ws) (on : GoesOn w' is) : GoesOn w (i :: is) := by
  unfold Way.take at h
  dsimp only at h
  split at h
  · rename_i hc
    split at h
    · cases h
    · rename_i hf
      split at h
      · rename_i hb
        cases h
        obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hw
        exact goesOn_turn (b := { view := after (s := s) w.view (.other others[p] ms)
                                  mine := broken s w.view (.other others[p] ms)
                                  theirs := brokenBySaying others[p] w.view.toShared ms }) hm n.2
          (fits_answers hf hn) (congrArg (Option.map _) (ite_eq_left hc)) rfl rfl (nil_judges (other_judges rules w.holds others[p] ms)
            (by rw [← w.kept.val_eq, ← (w.kept.next (other_grows (s := s) others[p] ms)).val_eq]; exact hb)) on
      · cases h
  · cases h

private theorem wait_goesOn {rules : Rules s others} {w w' : Way s others} {i : Item} {is : List Item}
    {n : Nat} {e : Expected ts s.event} {ws : List (Way s others)} {g : Bool}
    (hm : meansOf w.names.made s others w.seen w.view i.what = .ok (some (.wait n), e))
    (h : w.take rules i (.wait n) e = .ok (ws, g)) (hw : w' ∈ ws) (on : GoesOn w' is) : GoesOn w (i :: is) := by
  unfold Way.take at h
  dsimp only at h
  split at h
  · rename_i hc
    split at h
    · cases h
    · rename_i hf
      split at h
      · rename_i hb
        cases h
        obtain ⟨m, hn, rfl⟩ := List.mem_map.1 hw
        exact goesOn_turn (b := { view := w.view.wait n, mine := brokenByWaiting s w.view n
                                  theirs := others.flatMap (missed · w.view.toShared n) }) hm m.2
          (fits_answers hf hn) (congrArg (Option.map _) (ite_eq_left hc)) rfl rfl (nil_judges (wait_judges rules w.holds n)
            (by rw [← w.kept.val_eq]; exact hb)) on
      · cases h
  · cases h

private theorem step_goesOn {rules : Rules s others} {w w' : Way s others} {i : Item} {is : List Item}
    {ws : List (Way s others)} {g : Bool} (h : w.step rules i = .ok (ws, g)) (hw : w' ∈ ws) (on : GoesOn w' is) :
    GoesOn w (i :: is) := by
  unfold Way.step at h
  split at h
  · cases h
  · rename_i e hm
    split at h
    · cases h
    · rename_i hf
      cases h
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hw
      obtain ⟨m, turns, tells, plays⟩ := on
      have all : Knows w.names.made m.1.made := fun a j hj => m.2 a j (n.2 a j hj)
      exact ⟨⟨m.1, all⟩, turns,
        ⟨none, e, meansOf_more all hm, answers_more m.2 (fits_answers hf hn), tells⟩, plays⟩
  · rename_i hm
    rename_i t _
    cases t with
    | own => exact own_goesOn hm h hw on
    | other => exact other_goesOn hm h hw on
    | wait => exact wait_goesOn hm h hw on

private theorem mem_stepAll {rules : Rules s others} {i : Item} {w' : Way s others} : ∀ {ws : List (Way s others)},
    w' ∈ (stepAll rules i ws).1 → ∃ w, w ∈ ws ∧ ∃ on g, w.step rules i = .ok (on, g) ∧ w' ∈ on
  | [], h => by cases h
  | w :: ws, h => by
      unfold stepAll at h
      dsimp only at h
      split at h
      · obtain ⟨v, hv, hr⟩ := mem_stepAll h; exact ⟨v, .tail _ hv, hr⟩
      · rename_i hw
        rcases List.mem_append.1 h with h | h
        · exact ⟨w, .head _, _, _, hw, h⟩
        · obtain ⟨v, hv, hr⟩ := mem_stepAll h; exact ⟨v, .tail _ hv, hr⟩

private theorem mem_distinct {n : Nat} {ws : List (Way s others)} {w : Way s others} (h : w ∈ distinct n ws) : w ∈ ws := by
  have folded : ∀ (l : List (Way s others)) (acc : List (Way s others) × List (List String)),
      w ∈ (l.foldl (fun (kept, seen) w => let l := w.leaves
        if seen.contains l then (kept, seen) else (w :: kept, l :: seen)) acc).1 → w ∈ l ∨ w ∈ acc.1 := by
    intro l
    induction l with
    | nil => intro acc h; exact .inr h
    | cons v l ih =>
      intro acc h
      rcases ih _ h with h | h
      · exact .inl (.tail _ h)
      · dsimp only at h
        split at h
        · exact .inr h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl (.head _)
          · exact .inr h
  unfold distinct at h
  split at h
  · exact h
  · rcases folded _ _ (List.mem_reverse.1 h) with h | h
    · exact h
    · cases h

private theorem follow_goesOn {rules : Rules s others} : ∀ {items : List Item} {lost : Bool}
    {ws : List (Way s others)}, ws ≠ [] → follow rules lost ws items = none → ∃ w, w ∈ ws ∧ GoesOn w items
  | [], _, w :: _, _, _ => ⟨w, .head _, .refl _, [], rfl, fun a _ => ⟨a, rfl, fun _ => .inl⟩⟩
  | [], _, [], h, _ => absurd rfl h
  | i :: is, _, ws, _, h => by
      unfold follow at h
      dsimp only at h
      split at h
      · cases h
      · rename_i on hne
        obtain ⟨w', hw', go⟩ := follow_goesOn hne h
        obtain ⟨w, hw, _, _, hs, hin⟩ := mem_stepAll (mem_distinct (List.mem_of_mem_take hw'))
        exact ⟨w, hw, step_goesOn hs hin go⟩

/-- **A trace that passes tells of a run of the spec that breaks no judged rule.** There is one way to give
the names to ids, no two names to one id, and a run from the start on, such that each `in` line is the turn
that the run takes, which can happen then, and the `out` lines up to the next `in` line are what the spec
does in it. What the run breaks is only among the rules that are told as not judged. -/
theorem followAll_passed {now : Int} {items : List Item} (h : followAll s others now items = none) :
    ∃ (made : String → Option Ident) (turns : List (Turn s others)) (b : After ts),
      (∀ x y i, made x = some i → made y = some i → x = y) ∧
      Tells made {} (start s now) items turns ∧
      runFrom s others now turns = some b ∧
      ∀ x, x ∈ b.mine → x ∈ notJudged s others := by
  unfold followAll at h
  dsimp only at h
  split at h
  · rename_i hb
    obtain ⟨w, hw, m, turns, tells, plays⟩ := follow_goesOn (List.cons_ne_nil _ _) h
    obtain rfl := List.mem_singleton.1 hw
    obtain ⟨b, hp, hx⟩ := plays { view := start s now, mine := brokenNow s (start s now) } rfl
    refine ⟨m.1.made, turns, b, fun _ _ _ => m.1.one_to_one, tells, hp, fun x hxb => ?_⟩
    rcases hx x hxb with h | h
    · rw [Kept.val_eq] at hb
      exact nil_judges (start_judges {}) hb x h
    · exact h
  · cases h

end Tazuna.Verify
