import Tazuna.Semantics.Checked
import Tazuna.Semantics.FaultCover

namespace Tazuna.Ir

theorem targets_cover {P : List AnySite} {v : ServiceV} [Runnable v]
    (chk : Ir.Checked P v) {s : State v} (hs : Step.PendingInv P s) (x : Input v) (hx : x.Routed = true) :
    ∀ c ∈ classes v x (step v s x), c ∈ targets v (ruleNamesOf v) :=
  classes_covered chk.sites chk.reach (rulesListed_ofIr v) hs x hx


end Tazuna.Ir
