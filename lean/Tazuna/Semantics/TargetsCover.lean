import Tazuna.Semantics.Checked
import Tazuna.Semantics.FaultCover

namespace Tazuna.Ir

theorem targets_cover (T : List TypeDecl) {P : List AnySite} {v : ServiceV}
    (chk : Ir.Checked P T v) {s : State v} (hs : Step.PendingInv P s) (x : Input v) (hx : x.Routed = true) :
    ∀ c ∈ classes T v x (step T v s x), c ∈ targets T v (ruleNamesOf v) :=
  classes_covered T chk.sites chk.reach (rulesListed_ofIr v chk.literalRules) hs x hx

theorem faultTargets_cover (T : List TypeDecl) {P : List AnySite} {v : ServiceV}
    (chk : Ir.Checked P T v) (s : State v) (x : Input v) (f : Fault)
    (hf : (step T v s x).outcome = .halted (.fault f)) :
    ∀ a ∈ f.atoms, a ∈ faultTargetsOf v ∨ ∃ n, a = .effect n :=
  faultTargets_literal T chk.literalRules s x f hf

end Tazuna.Ir
