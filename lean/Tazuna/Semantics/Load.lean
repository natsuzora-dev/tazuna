import Tazuna.Ir.Load
import Tazuna.Semantics.Eval

namespace Tazuna.Ir.Load

variable {T : List TypeDecl}

theorem withModel_spec (p : Program T (.fn [] Ty.spec)) {G : List Ty} {d : Defs T G} (pre : Defs.Prefix p.defs d)
    (hd : d.All (Ty.Ok T true)) (hs : d.siteNames.Nodup) (names : GlobalTable String G) (m : Var G (.fn [] (.dsl .model [])))
    (pl : SpecPlace) : ((withModel p pre hd hs names m pl).eval ()).1 = p.eval () :=
  congrFun (Defs.get_liftPre pre p.root) ()

theorem SpecLoad.model_spec {s : SpecLoad} {name : String} {p : Program s.pr.T modelRoot} (h : s.model name = .ok p) :
    (p.eval ()).1 = s.program.eval () := by
  simp only [SpecLoad.model, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i x _
    obtain ⟨st, m⟩ := x
    split at h
    · cases h
    · cases h
      exact withModel_spec _ _ (Defs.all_mono (fun _ h => h.1) _ st.ok) (st.sitesNodup rfl) _ _ _

end Tazuna.Ir.Load
