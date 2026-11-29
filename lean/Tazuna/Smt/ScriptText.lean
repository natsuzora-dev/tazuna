import Tazuna.Smt.Script

/-! A script's text is one function of its assertions however they are split: writing a prefix and then the goals
added to it gives the text of writing the whole script at once (`extend_append`). So the text a search sends for a
cube, a shared prefix and then the cube's goal, is the text of the cube's whole script. -/

namespace Tazuna.Smt

theorem Term.refFrees_append : (as bs : List Term) → Term.refFrees (as ++ bs) = (Term.refFrees as && Term.refFrees bs)
  | [], _ => by simp [Term.refFrees]
  | a :: as, bs => by simp [Term.refFrees, Term.refFrees_append as bs, Bool.and_assoc]

theorem Term.extracts_append : (as bs : List Term) → (D : Defs) → Term.extracts (as ++ bs) D =
    ((Term.extracts as D).1 ++ (Term.extracts bs (Term.extracts as D).2).1,
      (Term.extracts bs (Term.extracts as D).2).2)
  | [], _, _ => by simp [Term.extracts]
  | a :: as, bs, D => by simp [Term.extracts, Term.extracts_append as bs]

/-- Definitions that keep every entry of `D` start with `D`'s entries. -/
theorem Defs.Le.entries {D D' : Defs} (h : D.Le D') :
    D'.entries.toList = D.entries.toList ++ D'.entries.toList.drop D.entries.size := by
  have hsz : D.entries.size ≤ D'.entries.size := by
    rcases Nat.eq_zero_or_pos D.entries.size with h0 | hpos
    · omega
    · have he := h (D.entries.size - 1) _ (Array.getElem?_eq_getElem (by omega))
      have := (Array.getElem?_eq_some_iff.1 he).1
      omega
  have ht : D'.entries.toList.take D.entries.size = D.entries.toList := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take]
    split
    · rename_i hi
      have := h i _ (Array.getElem?_eq_getElem hi)
      simp only [Array.getElem?_toList] at *
      rw [this, Array.getElem?_eq_getElem hi]
    · rename_i hi
      exact (List.getElem?_eq_none (by simp; omega)).symm
  conv => lhs; rw [← List.take_append_drop D.entries.size D'.entries.toList]
  rw [ht]

theorem foldlM_pushSort {dts : List Datatype} {vars : List Srt} : (l : List (Term × Term)) → (init r : Array Srt) →
    l.foldlM (pushSort dts vars) init = some r → ∃ ys, r.toList = init.toList ++ ys ∧ ys.length = l.length
  | [], init, r, h => by simp at h; subst h; exact ⟨[], by simp, rfl⟩
  | e :: l, init, r, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hl⟩ := h
    simp only [pushSort, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ha
    obtain ⟨srt, -, rfl⟩ := ha
    obtain ⟨ys, hys, hl'⟩ := foldlM_pushSort l _ r hl
    exact ⟨srt :: ys, by simp [hys], by simp [hl']⟩

theorem defineLines_append : (i : Nat) → (a b : List ((Term × Term) × Srt)) →
    defineLines i (a ++ b) = defineLines i a ++ defineLines (i + a.length) b
  | _, [], _ => by simp [defineLines]
  | i, ((_, _), _) :: a, b => by
    simp only [List.cons_append, defineLines, defineLines_append (i + 1) a b, List.length_cons, List.cons.injEq,
      true_and]
    rw [Nat.add_assoc, Nat.add_comm 1]

theorem linesText_append (a b : List String) : linesText (a ++ b) = linesText a ++ linesText b := by
  simp [linesText, String.join_append]

theorem ScriptPrefix.extend_some {p p' : ScriptPrefix} {goals : List Term} (h : p.extend goals = some p') :
    Term.refFrees goals = true ∧ ∃ sorts,
      ((Term.extracts goals p.defs).2.entries.toList.drop p.defs.entries.size).foldlM
        (pushSort p.script.datatypes p.script.vars) p.sorts = some sorts ∧
      p' = ⟨{ p.script with asserts := p.script.asserts ++ goals }, (Term.extracts goals p.defs).2, sorts,
        ⟨p.parts.head ++ linesText (defineLines p.defs.entries.size
          (((Term.extracts goals p.defs).2.entries.toList.drop p.defs.entries.size).zip
            (sorts.toList.drop p.sorts.size))),
         p.parts.body ++ linesText ((Term.extracts goals p.defs).1.map fun g => s!"(assert {g.print})"), p.parts.tail⟩,
        Sha256.hex (frame [p.digest, linesText (defineLines p.defs.entries.size
          (((Term.extracts goals p.defs).2.entries.toList.drop p.defs.entries.size).zip
            (sorts.toList.drop p.sorts.size))),
          linesText ((Term.extracts goals p.defs).1.map fun g => s!"(assert {g.print})")]).toUTF8⟩ := by
  unfold ScriptPrefix.extend at h
  by_cases hr : Term.refFrees goals = true
  · cases hf : ((Term.extracts goals p.defs).2.entries.toList.drop p.defs.entries.size).foldlM
        (pushSort p.script.datatypes p.script.vars) p.sorts with
    | none => simp [hr, guard, hf] at h
    | some sorts =>
      simp only [hr, guard, ite_true, hf] at h
      exact ⟨hr, sorts, rfl, (Option.some.inj h).symm⟩
  · simp [hr, guard, failure] at h

/-- Writing a prefix and then goals after it is writing the script with both at once: the same text in the same
parts, the same script and the same definitions. -/
theorem ScriptPrefix.extend_append {p p1 p2 : ScriptPrefix} {as bs : List Term} (hw : p.defs.Wf)
    (h1 : p.extend as = some p1) (h2 : p1.extend bs = some p2) :
    ∃ p', p.extend (as ++ bs) = some p' ∧ p'.parts = p2.parts ∧ p'.script = p2.script := by
  obtain ⟨hr1, s1, hs1, rfl⟩ := ScriptPrefix.extend_some h1
  obtain ⟨hr2, s2, hs2, rfl⟩ := ScriptPrefix.extend_some h2
  dsimp only at hs2 ⊢
  have hok1 := Term.extracts_ok as p.defs hw
  have hok2 := Term.extracts_ok bs _ hok1.1
  have e1 := Defs.Le.entries hok1.2.1
  have e2 := Defs.Le.entries hok2.2.1
  generalize hD1 : (Term.extracts as p.defs).2 = D1 at hs1 hs2 e1 e2 hok2
  generalize hD2 : (Term.extracts bs D1).2 = D2 at hs2 e2
  generalize hf1 : D1.entries.toList.drop p.defs.entries.size = f1 at hs1 e1
  generalize hf2 : D2.entries.toList.drop D1.entries.size = f2 at hs2 e2
  have hl1 : D1.entries.size = p.defs.entries.size + f1.length := by
    have := congrArg List.length e1; simpa using this
  have hfresh : D2.entries.toList.drop p.defs.entries.size = f1 ++ f2 := by
    rw [e2, e1, List.append_assoc, List.drop_left' (by simp)]
  obtain ⟨ys1, hy1, hyl1⟩ := foldlM_pushSort f1 _ _ hs1
  obtain ⟨ys2, hy2, hyl2⟩ := foldlM_pushSort f2 _ _ hs2
  have hfold : (f1 ++ f2).foldlM (pushSort p.script.datatypes p.script.vars) p.sorts = some s2 := by
    rw [List.foldlM_append]; simp [hs1, hs2]
  cases hext : p.extend (as ++ bs) with
  | none =>
    unfold ScriptPrefix.extend at hext
    simp [Term.refFrees_append, hr1, hr2, Term.extracts_append, hD1, hD2, hfresh, hfold, guard] at hext
  | some p' =>
    obtain ⟨-, s', hs', rfl⟩ := ScriptPrefix.extend_some hext
    rw [Term.extracts_append, hD1, hD2, hfresh, hfold, Option.some.injEq] at hs'
    rw [← hs']
    refine ⟨_, rfl, ?_, by simp [List.append_assoc]⟩
    have hd1 : s1.toList.drop p.sorts.size = ys1 := by rw [hy1]; simp
    have hd2 : s2.toList.drop s1.size = ys2 := by rw [hy2]; simp
    have hd12 : s2.toList.drop p.sorts.size = ys1 ++ ys2 := by rw [hy2, hy1, List.append_assoc]; simp
    have hz : (f1 ++ f2).zip (ys1 ++ ys2) = f1.zip ys1 ++ f2.zip ys2 := List.zip_append (by omega)
    have hzl : (f1.zip ys1).length = f1.length := by simp [List.length_zip]; omega
    simp only [Term.extracts_append, hD1, hD2, hfresh, hd1, hd2, hd12, hz, defineLines_append, hzl, ← hl1,
      List.map_append, linesText_append, String.append_assoc]

end Tazuna.Smt
