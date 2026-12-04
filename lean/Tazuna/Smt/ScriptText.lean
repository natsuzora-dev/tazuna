import Tazuna.Smt.Script

/-! A script's text is one function of its assertions however they are split: writing a prefix and then the goals
added to it gives the text of writing the whole script at once (`extend_append`), since both add the assertions one at
a time. So the text a search sends for a cube, a shared prefix and then the cube's goal, is the text of the cube's
whole script. -/

namespace Tazuna.Smt

theorem ScriptPrefix.add_script (p : ScriptPrefix) (goal : TTerm .bool) :
    (p.add goal).script = { p.script with asserts := p.script.asserts ++ [goal] } := rfl

/-- Adding goals keeps the prefix's script but for its assertions. -/
theorem ScriptPrefix.extend_script : (p : ScriptPrefix) → (goals : List (TTerm .bool)) →
    (p.extend goals).script = { p.script with asserts := p.script.asserts ++ goals }
  | p, [] => by simp [ScriptPrefix.extend]
  | p, g :: gs => by
    simp only [ScriptPrefix.extend, List.foldl_cons]
    rw [← ScriptPrefix.extend, ScriptPrefix.extend_script (p.add g) gs, ScriptPrefix.add_script]
    simp

/-- Writing a prefix and then goals after it is writing the script with both at once. -/
theorem ScriptPrefix.extend_append (p : ScriptPrefix) (as bs : List (TTerm .bool)) :
    p.extend (as ++ bs) = (p.extend as).extend bs := by
  simp [ScriptPrefix.extend, List.foldl_append]

end Tazuna.Smt
