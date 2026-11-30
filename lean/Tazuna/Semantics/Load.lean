import Tazuna.Ir.Load
import Tazuna.Semantics.Eval

/-! What loading gives the semantics: a model's program evaluates `spec()` to the value `spec()`'s own program does. -/

namespace Tazuna.Ir.Load

/-- A model's program gives `spec()` the value `spec()`'s own program gives it. -/
theorem withModel_spec (p : Program (.fn [] Ty.spec)) {G : List Ty} {d : Defs G} (pre : Defs.Prefix p.defs d)
    (m : Var G (.fn [] (.dsl .model []))) : ((withModel p pre m).eval ()).1 = p.eval () :=
  congrFun (Var.get_liftPre pre p.root) ()

/-- prove, explore and search judge the `spec()` of a model's program, test and verify that of `load`'s: they are the
one value. -/
theorem loadModel_spec {j : Lean.Json} {name : String} {r : Program (.fn [] Ty.spec) × Program modelRoot}
    (h : loadModel j name = .ok r) : load j = .ok r.1 ∧ (r.2.eval ()).1 = r.1.eval () := by
  simp only [loadModel, bind, Except.bind] at h
  cases hs : loadSpec j with
  | error e => simp [hs] at h
  | ok s =>
    simp only [hs] at h
    split at h
    · cases h
    · rename_i x _
      obtain ⟨st, m⟩ := x
      cases h
      exact ⟨by simp [load, hs, Except.map], withModel_spec _ _ _⟩

end Tazuna.Ir.Load
