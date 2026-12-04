import Tazuna.Smt.Script

/-! A script's text is one function of its assertions however they are split: writing a prefix and then the goals
added to it gives the text of writing the whole script at once (`extend_append`), since both add the assertions one at
a time. So the text a search sends for a cube, a shared prefix and then the cube's goal, is the text of the cube's
whole script. -/

namespace Tazuna.Smt

theorem ScriptPrefix.add_script {p p' : ScriptPrefix} {goal : TTerm .bool} (h : p.add goal = some p') :
    p'.script = { p.script with asserts := p.script.asserts ++ [goal] } := by
  unfold ScriptPrefix.add at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl

/-- Adding goals keeps the prefix's script but for its assertions. -/
theorem ScriptPrefix.extend_script : {p p' : ScriptPrefix} → {goals : List (TTerm .bool)} → p.extend goals = some p' →
    p'.script = { p.script with asserts := p.script.asserts ++ goals }
  | p, p', [], h => by simp_all [ScriptPrefix.extend]
  | p, p', g :: gs, h => by
    simp only [ScriptPrefix.extend, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, hrest⟩ := h
    rw [ScriptPrefix.extend_script (p := q) (goals := gs) hrest, ScriptPrefix.add_script hq]
    simp

/-- Writing a prefix and then goals after it is writing the script with both at once. -/
theorem ScriptPrefix.extend_append {p p1 p2 : ScriptPrefix} {as bs : List (TTerm .bool)}
    (h1 : p.extend as = some p1) (h2 : p1.extend bs = some p2) : p.extend (as ++ bs) = some p2 := by
  simp only [ScriptPrefix.extend] at *
  simp [List.foldlM_append, h1, h2]

end Tazuna.Smt
