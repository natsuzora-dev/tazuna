import Tazuna.Smt.Script

namespace Tazuna.Smt

theorem ScriptPrefix.add_script (p : ScriptPrefix) (goal : Term .bool) :
    (p.add goal).script = { p.script with asserts := p.script.asserts ++ [goal] } := rfl

theorem ScriptPrefix.extend_script : (p : ScriptPrefix) → (goals : List (Term .bool)) →
    (p.extend goals).script = { p.script with asserts := p.script.asserts ++ goals }
  | p, [] => by simp [ScriptPrefix.extend]
  | p, g :: gs => by
    simp only [ScriptPrefix.extend, List.foldl_cons]
    rw [← ScriptPrefix.extend, ScriptPrefix.extend_script (p.add g) gs, ScriptPrefix.add_script]
    simp

theorem ScriptPrefix.extend_append (p : ScriptPrefix) (as bs : List (Term .bool)) :
    p.extend (as ++ bs) = (p.extend as).extend bs := by
  simp [ScriptPrefix.extend, List.foldl_append]

end Tazuna.Smt
