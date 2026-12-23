import Tazuna.Smt.Encode.Picks

/-! The claims of the built-ins on strings, times, conditions and ids. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : Signatures} {M : SolverModel} {L : Layout T} {t : TermTable}

theorem length_ok : PrimOk T M L .length := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps ((at_keeps (M := M) (fun a _ => .int a.toStr.1.length) (len_keeps _) (fun X hX => (Rel.str (c := xs.hd) hx hX))
    (fun X hX => (Rel.str (c := xs.hd) hx hX))).mono fun _ _ h => (RelWith_int L).2 h)

theorem dateFromEpochDay_ok : PrimOk T M L .dateFromEpochDay := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps fun X hX => (RelWith_point L).2 ((Rel.int (c := xs.hd) hx hX))

theorem durationMilliseconds_ok : PrimOk T M L .durationMilliseconds := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps fun X hX => (RelWith_span L).2 ((Rel.int (c := xs.hd) hx hX))

theorem dateAddDays_ok : PrimOk T M L .dateAddDays := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .int (a.toInt + b.toInt)) (add_keeps _ _) (fun X hX => (Rel.point (c := xs.hd) hx hX))
    (fun X hX => (Rel.int (c := xs.tl.hd) hy hX))).mono fun _ _ h => (RelWith_point L).2 h)

theorem durationAdd_ok : PrimOk T M L .durationAdd := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .int (a.toInt + b.toInt)) (add_keeps _ _) (fun X hX => (Rel.span (c := xs.hd) hx hX))
    (fun X hX => (Rel.span (c := xs.tl.hd) hy hX))).mono fun _ _ h => (RelWith_span L).2 h)

theorem instantAdd_ok : PrimOk T M L .instantAdd := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .int (a.toInt + b.toInt)) (add_keeps _ _) (fun X hX => (Rel.point (c := xs.hd) hx hX))
    (fun X hX => (Rel.span (c := xs.tl.hd) hy hX))).mono fun _ _ h => (RelWith_point L).2 h)

theorem dateDaysBetween_ok : PrimOk T M L .dateDaysBetween := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .int (a.toInt - b.toInt)) (sub_keeps _ _) (fun X hX => (Rel.point (c := xs.tl.hd) hy hX))
    (fun X hX => (Rel.point (c := xs.hd) hx hX))).mono fun _ _ h => (RelWith_int L).2 h)

theorem instantDiff_ok : PrimOk T M L .instantDiff := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .int (a.toInt - b.toInt)) (sub_keeps _ _) (fun X hX => (Rel.point (c := xs.tl.hd) hy hX))
    (fun X hX => (Rel.point (c := xs.hd) hx hX))).mono fun _ _ h => (RelWith_span L).2 h)

theorem instantIsBefore_ok : PrimOk T M L .instantIsBefore := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .bool (decide (a.toInt < b.toInt))) (lt_keeps _ _) (fun X hX => (Rel.point (c := xs.hd) hx hX))
    (fun X hX => (Rel.point (c := xs.tl.hd) hy hX))).mono fun _ _ h => (relV_bool _ _).2 h)

theorem instantIsAfter_ok : PrimOk T M L .instantIsAfter := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, y, _) ⟨hx, hy, _⟩ => one_keeps ((at_keeps (M := M) (fun a b => .bool (decide (a.toInt < b.toInt))) (lt_keeps _ _) (fun X hX => (Rel.point (c := xs.tl.hd) hy hX))
    (fun X hX => (Rel.point (c := xs.hd) hx hX))).mono fun _ _ h => (relV_bool _ _).2 h)

theorem durationSeconds_ok : PrimOk T M L .durationSeconds := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps ((scaleT_keeps _ _).mono fun X hX h => (RelWith_span L).2 <|
    (h M).trans (congrArg (fun v : Val => Val.int (v.toInt * _)) ((Rel.int (c := xs.hd) hx ((Build.le _).trans hX)))))

theorem durationMinutes_ok : PrimOk T M L .durationMinutes := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps ((scaleT_keeps _ _).mono fun X hX h => (RelWith_span L).2 <|
    (h M).trans (congrArg (fun v : Val => Val.int (v.toInt * _)) ((Rel.int (c := xs.hd) hx ((Build.le _).trans hX)))))

theorem durationHours_ok : PrimOk T M L .durationHours := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs (x, _) ⟨hx, _⟩ => one_keeps ((scaleT_keeps _ _).mono fun X hX h => (RelWith_span L).2 <|
    (h M).trans (congrArg (fun v : Val => Val.int (v.toInt * _)) ((Rel.int (c := xs.hd) hx ((Build.le _).trans hX)))))

theorem fresh_ok : PrimOk T M L .fresh := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine (fun xs (x, y, _) ⟨hx, hy, _⟩ => .bind (variant_keeps (M := M)) fun h1 v hv =>
    one_keeps fun X hX => ?_)
  obtain ⟨F, e⟩ := hv X hX
  have hx' := (Rel.le (a := .dsl .fresh []) (h1.trans hX) hx).2
  simp only [RelDsl.val] at hx'
  refine (RelWith_id L).2 ⟨F.d, F.n, F.h, e.trans ?_⟩
  exact (congrArg (fun a => Val.ctor F.d 0 [a, _]) hx').trans
    (congrArg (fun b => Val.ctor F.d 0 [_, b]) (Rel.str (c := xs.tl.hd) hy (h1.trans hX)))

theorem outsideId_ok : PrimOk T M L .outsideId := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine (fun xs (x, _) ⟨hx, _⟩ => .bind (variant_keeps (M := M)) fun h1 v hv =>
    one_keeps fun X hX => ?_)
  obtain ⟨F, e⟩ := hv X hX
  exact (RelWith_id L).2 ⟨F.d, F.n, F.h, e.trans (congrArg (fun a => Val.ctor F.d 1 [a]) (Rel.str (c := xs.hd) hx (by le_chain)))⟩

theorem require_ok : PrimOk T M L .require := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  refine fun xs (c, e, n, _) ⟨hc, he, hn, _⟩ => .bind (CodeIn.app_keeps (f := xs.tl.tl.hd) hn .nil () trivial) fun h1 v hv =>
    termOf_keeps (T := T) (M := M) fun r _ hr => .bind (adt_keeps M (n := .prelude .result) (args := [argOf args 0, argOf args 1]) ⟨1, by simp⟩) fun h2 err herr =>
    .ofG <| .mono (choose_keeps (T := T) (M := M) (Ty.toBool c)) fun X hX h => ?_
  have hX := (Build.le _).trans hX
  obtain ⟨hex, hrel⟩ := h (Rel.bool (c := xs.hd) hc (h1.trans (h2.trans hX)))
  have hv := hv X (by le_chain)
  have he := hr X (h2.trans hX) e (Rel.le (h1.trans (h2.trans hX)) he)
  refine ⟨fun h => hrel _ ?_, fun φs hs => hex.trans ?_⟩
  · show RelV L (Ty.result _ _) (if Ty.toBool c then n () else Ty.error e) _
    cases hb : Ty.toBool c
    · exact herr X hX (e, ()) ⟨_, _, rfl, he, rfl⟩
    · rw [hb] at hex
      exact (rel_term (c := v.1) rfl _ (h2.trans hX)).1 (hv.1 (hex.1 h))
  · show (if Ty.toBool c = true then _ else True) ↔ if Ty.toBool c = true then (φs.2.2.1 () ()).1 else True
    cases Ty.toBool c
    · exact Iff.rfl
    · exact (hv.2 φs.2.2.1 () hs.2.2.1 trivial).1

end Tazuna.Smt
