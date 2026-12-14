import Tazuna.Ir.Load
import Tazuna.Semantics.Eval

namespace Tazuna.Ir.Load

theorem withModel_spec (p : Program (.fn [] Ty.spec)) {G : List Ty} {d : Defs G} (pre : Defs.Prefix p.defs d)
    (hd : d.All (Ty.Ok p.types true)) (hs : d.siteNames.Nodup) (names : GlobalTable String G) (m : Var G (.fn [] (.dsl .model [])))
    (pl : SpecPlace) : ((withModel p pre hd hs names m pl).eval ()).1 = p.eval () :=
  congrFun (Defs.get_liftPre pre p.root) ()

theorem loadModel_spec {j : Trace.Wire} {module name : String} {r : Program (.fn [] Ty.spec) × Program modelRoot}
    (h : loadModel j module name = .ok r) : load j module = .ok r.1 ∧ (r.2.eval ()).1 = r.1.eval () := by
  simp only [loadModel, bind, Except.bind] at h
  cases hs : loadSpec j module with
  | error e => simp [hs] at h
  | ok s =>
    simp only [hs] at h
    split at h
    · cases h
    · rename_i x _
      obtain ⟨st, m⟩ := x
      split at h
      · cases h
      · cases h
        exact ⟨by simp [load, hs, Except.map], withModel_spec _ _ (Defs.all_mono (fun _ h => h.1) _ st.ok) (st.sitesNodup rfl) _ _ _⟩

end Tazuna.Ir.Load
