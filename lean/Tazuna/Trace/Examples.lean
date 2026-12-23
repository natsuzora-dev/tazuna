import Tazuna.Trace.Verify
import Tazuna.Semantics.StepExamples

namespace Tazuna.Trace.Examples

open Tazuna.Ir Tazuna.Ir.StepExamples

#guard holds <| svc.eventNames == ["peer.moved"]
#guard holds <| ServiceV.eventNames { svc with subscriptions := svc.subscriptions ++ svc.subscriptions.map ({ · with declaredBy := "other" }) } ==
  ["peer.moved", "other.moved"]

end Tazuna.Trace.Examples
