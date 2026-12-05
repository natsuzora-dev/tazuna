import Tazuna.Trace.Verify
import Tazuna.Semantics.StepExamples

namespace Tazuna.Trace.Examples

open Tazuna.Ir Tazuna.Ir.StepExamples

#guard svc.eventNames == ["moved"]
#guard ({ svc with subscriptions := svc.subscriptions ++ svc.subscriptions.map ({ · with source := some "other" }) } : ServiceV).eventNames ==
  ["peer.moved", "other.moved"]

end Tazuna.Trace.Examples
